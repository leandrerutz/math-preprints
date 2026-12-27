"""Read the actual LaTeX data and reconstruct certificates without decompose.py.

Usage: python3 article.py ../paper/Bermond.tex [paper-examples.json]
Only verify.py is imported from this package. The optional JSON file
receives the four-layer examples and the three-, five- and seven-layer
products built from the article's K9 table.
"""
from collections import Counter
from pathlib import Path
import json
import re
import sys

from verify import verify


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def edge(a, b):
    check(a != b, "loop")
    return (a, b) if a < b else (b, a)


def pairs(path, close=False):
    return [edge(x, y) for x, y in zip(path, path[1:] + (path[:1] if close else []))]


def walk(edges, n):
    """Peel one edge at a time. Reject short circuits and missing edges."""
    pending = set(edges)
    check(len(pending) == len(edges) == n, "wrong or repeated edges in ring")
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    check(all(len(x) == 2 for x in adj), "degree not two")
    path = [0]
    while pending:
        i = path[-1]
        j = next((v for v in sorted(adj[i]) if edge(i, v) in pending), None)
        check(j is not None, "more than one circuit")
        pending.remove(edge(i, j))
        path.append(j)
    check(path[-1] == 0 and sorted(path[:-1]) == list(range(n)), "not Hamiltonian")
    return path[:-1]


def checked(G, H, walks):
    cert = {"G": G, "H": H, "product": walks}
    n, m = verify(cert)
    print("PASS", len(G[0]), "x", len(H[0]), "with", len(walks),
          "cycles,", n, "vertices,", m, "edges")
    return cert


def cores(txt):
    rows = re.findall(r"([34])&(Red|Blue)&\\texttt\{([0-9 ]+)\}", txt)
    detours = re.findall(r"\\text\{(red|blue)\}&([0-3])&([pq_0-3,]+)", txt)
    check(len(rows) == len(detours) == 4, "missing four-layer data")
    inner = {int(j): (name.title(), seq.split(",")) for name, j, seq in detours}
    check(set(inner) == set(range(4)), "missing detour layer")
    for L0 in (3, 4):
        # We use coordinates (layer, column), independent of the printed order.
        rings = {}
        for length, name, data in rows:
            if int(length) == L0:
                path = [(int(r), int(i)) for i, r in data.split()]
                rings[name] = pairs(path, True)
        check(set(rings) == {"Red", "Blue"}, "missing base color")
        for L in range(L0, 11, 2):
            def enc(p):
                return p[0]*L + p[1]

            def v(i, cut):
                return edge((cut, i), ((cut+1) % 4, i))

            R, B = rings["Red"], rings["Blue"]
            check([i for i in range(L) if v(i, 1) in B] == [0], "cut 12")
            check(all(v(i, 0) in B and v(i, 2) in R for i in range(2, L)),
                  "wrong terminal verticals")
            tours = [walk([edge(enc(a), enc(b)) for a, b in color], 4*L)
                     for color in (R, B)]
            yield checked([list(range(4))], [list(range(L))], tours)
            for layer in range(4):
                name, data = inner[layer]
                check(name == ("Red" if layer < 2 else "Blue"), "wrap color")
                left, right = (layer, L-1), (layer, 0)
                detour = [(int(tok[2]), L + int(tok[0] == "q")) for tok in data]
                rings[name].remove(edge(left, right))
                rings[name].extend(pairs([left, *detour, right]))


def read_matching(txt, symbol):
    parts = re.findall(symbol + r"=\\\{([0-8,]+)\\\}", txt)
    check(len(parts) == 1, "matching text")
    result = [edge(int(a), int(b)) for a, b in parts[0].split(",")]
    check(len(result) == 4 and len({i for e in result for i in e}) == 8,
          "not a matching")
    return set(result)


def k9(txt):
    row = (r"^([0-3])&\\texttt\{([0-8]{9})\}&\\texttt\{([0-8]{9})\}"
           r"&\\\(([0-8]{2})_\{\\([BD])\}\\\)&\\texttt\{([0-8]{9})\}")
    table = re.findall(row, txt, re.MULTILINE)
    check([i for i, *_ in table] == list("0123"), "K9 table")
    M, K = (read_matching(txt, s) for s in ("M", "K"))
    check(M.isdisjoint(K), "matching overlap")
    V = set(range(9))
    H, P, Q, J, tags = [], [], [], [], []
    for i, h, p, xy, c, q in table:
        h, p, q = (list(map(int, w)) for w in (h, p, q))
        check(all(set(w) == V for w in (h, p, q)), "nonspanning list")
        e = edge(*map(int, xy))
        check(e in pairs(h, True) and e in pairs(p), "lost mark")
        tag = edge(p[0], p[-1])
        check(tag in pairs(q), "missing distinguished copy")
        H.append(h)
        P.append(p)
        Q.append(q)
        tags.append(tag)
        J.append((e, c))

    def ends(paths):
        return sorted(x for p in paths for x in (p[0], p[-1]))

    def vertices(match):
        return sorted(x for e in match for x in e)

    all_edges = Counter(x for h in H for x in pairs(h, True))
    check(len(all_edges) == 36 and max(all_edges.values()) == 1, "input K9")
    pp = Counter(x for p in P for x in pairs(p))
    qq = Counter(x for q in Q for x in pairs(q))
    check(ends(P) == vertices(M) and pp + Counter(M) == all_edges, "primary balance")
    check(ends(Q) == vertices(K) and qq + Counter(K) == pp + Counter(tags),
          "second balance")
    check(all(tag in pp for tag in tags), "parallel-copy example")
    check(set(pairs(H[0], True)) - set(pairs(P[0])) == {(1, 7)}
          and (1, 7) not in M, "main gap")
    for c in ("B", "D"):
        inc = vertices(e for e, label in J if c == label)
        check(len(inc) == len(set(inc)), "vertical conflict")
    tree = list(M) + [e for e, _ in J]
    reached = {0}
    for _ in range(8):
        reached.update(a for e in tree if set(e) & reached for a in e)
    check(len(set(tree)) == 8 and reached == V, "not a spanning tree")
    printed = re.findall(r"M\\cup K=\(([0-8,]+)\)", txt)
    check(len(printed) == 1, "missing alternating path")
    path = list(map(int, printed[0].split(",")))
    check(set(path) == V and set(pairs(path)[::2]) == K and set(pairs(path)[1::2]) == M,
          "alternating path")

    # Walk through the actual changes represented by Figure 2.
    data = re.findall(r"\\pivotside\{[^}]+\}\{[^}]+\}\{(\d)\}\{([0-8,]+)\}", txt)
    check(len(data) == 6, "missing diagram data")
    sides = []
    for length, seq in data:
        a = list(map(int, seq.split(",")))
        check(len(a) == int(length)+1 and a[0] == 1, "wrong diagram length")
        sides.append(a)
    for i, owner in enumerate((2, 3, 1)):
        before, after = sides[2*i:2*i+2]
        check(after == [1, *before[:0:-1]], "side reversal")
        check(before[-1] == (7, 3, 5)[i] and after[-1] == (3, 5, 8)[i],
              "wrong pivot successor")
        p = P[owner]
        j = p.index(1)
        check(after in (p[j:], p[j::-1]), "figure disagrees with table")

    # A fully specified pivot sequence for each round. Recover the old
    # sides and perform the simultaneous change using just vertex lists.
    def replay(source, protected, moves, goal, match):
        opened, unused = {}, set()
        for owner, c, chain in moves:
            check(owner not in opened and c not in vertices(unused), "bad start")
            cut = edge(c, chain[0])
            check(cut in pairs(source[owner], True) and cut != protected[owner], "bad cut")
            halves = {}
            for j, p in opened.items():
                k = p.index(c)
                check(0 < k < 8, "internal pivot")
                halves[p[0]] = (j, p[k::-1])
                halves[p[-1]] = (j, p[k:])
            check(chain[-1] not in halves and chain[-1] != c, "bad partner")
            for x, y in zip(chain, chain[1:]):
                j, side = halves[x]
                check(side[1] == y and edge(c, y) != protected[j], "invalid chain")
            for j, p in list(opened.items()):
                a, b = halves[p[0]][1][1:], halves[p[-1]][1][1:]
                opened[j] = ((a if p[0] in chain else a[::-1]) + [c]
                             + (b[::-1] if p[-1] in chain else b))
            h = source[owner]
            i = h.index(c)
            direction = 1 if h[i-1] == chain[0] else -1
            opened[owner] = [h[(i + direction*t) % 9] for t in range(9)]
            unused.add(edge(c, chain[-1]))
            check(ends(opened.values()) == vertices(unused), "endpoint invariant")
            check(all(protected[j] is None or protected[j] in pairs(p)
                      for j, p in opened.items()), "a protected copy moved")
            now = Counter(x for p in opened.values() for x in pairs(p))
            was = Counter(x for i in opened for x in pairs(source[i], True))
            check(now + Counter(unused) == was, "edge invariant")
        check([opened[i] for i in range(4)] == goal and unused == match, "pivot replay")

    replay(H, [None] + [e for e, _ in J[1:]],
           [(3, 3, [2]), (2, 5, [6]), (1, 4, [5, 7]), (0, 1, [7, 3, 5, 8])], P, M)
    replay(P, tags,
           [(1, 2, [0]), (3, 1, [3]), (0, 7, [0, 3, 8]), (2, 6, [8, 7, 1, 0, 2, 4])], Q, K)
    print("PASS example path lists, marked edges, both pivot rounds and Figure 2")

    def copy(e, layer):
        return edge(*(9*layer + i for i in e))

    def vertical(x, i, j):
        return edge(x+9*i, x+9*j)

    rings = [[] for _ in range(5)]
    for i in range(4):
        for r in (0, 1):
            rings[i].extend(copy(e, r) for e in pairs(P[i]))
        rings[i].extend(vertical(x, 0, 1) for x in tags[i])
        rings[i].extend(copy(e, 2) for e in pairs(H[i], True))
    for r in (0, 1):
        rings[4].extend(copy(e, r) for e in M)
    rings[4].extend(vertical(x, 0, 1) for x in V - set(vertices(M)))
    for r in (0, 1):
        rings[4].extend(vertical(x, r, 2) for x in V)
    for i, (e, label) in enumerate(J):
        r = 1 if label == "B" else 0
        for layer in (2, r):
            a = copy(e, layer)
            rings[i].remove(a)
            rings[4].append(a)
        for x in e:
            a = vertical(x, r, 2)
            rings[4].remove(a)
            rings[i].append(a)
        walk(rings[i], 27)
    insert = [pairs(q) for q in Q]
    for i in range(4):
        insert[i].remove(tags[i])
    insert.append(pairs(path))
    exits = [set((q[0], q[-1])) for q in Q] + [V - set(vertices(K))]
    for m in (3, 5, 7):
        yield checked([list(range(m))], H, [walk(g, m*9) for g in rings])
        if m == 7:
            break

        def shift(x):
            return x if x < 9 else x + 18

        for i, g in enumerate(rings):
            starts = {x for x, y in g if x < 9 and y == x+9}
            expected = set(tags[i]) if i < 4 else V - set(vertices(M))
            check(starts == expected, "wrong cut")
            new = [edge(shift(x), shift(y)) for x, y in g if not (x < 9 and y == x+9)]
            new.extend(vertical(x, 0, 1) for x in starts)
            new.extend(vertical(x, 1, 2) for x in exits[i])
            new.extend(vertical(x, 2, 3) for x in starts)
            for r in (1, 2):
                new.extend(copy(e, r) for e in insert[i])
            rings[i] = new


if __name__ == "__main__":
    contents = Path(sys.argv[1]).read_text(encoding="utf-8")
    certs = list(cores(contents)) + list(k9(contents))
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(certs, separators=(",", ":")) + "\n",
                                     encoding="utf-8")
    print("PASS", len(certs), "decompositions from manuscript data")


