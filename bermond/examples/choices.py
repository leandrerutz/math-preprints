"""All second-opening schedules for the K9 example in the manuscript.

No functions from the general constructor are used. This program recomputes
the pivot choices, including discarded chains, using vertex lists. It uses
article.py to obtain the initial three-layer certificate and verify.py to
validate every five-layer product. Run from the examples directory with
python3 choices.py ../paper/Bermond.tex
"""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import re
import sys
from article import check, edge, k9, pairs, read_matching, walk
from verify import verify

V = set(range(9))


def covered(edges):
    return {x for e in edges for x in e}


def tips(path):
    return edge(path[0], path[-1])


def moves(P, paths, c, stats):
    """Enumerate both incidence choices from each unopened cycle."""
    side = {}
    for i, p in paths.items():
        j = p.index(c)
        check(0 < j < len(p)-1, "pivot is an endpoint")
        side[p[0]] = (i, p[j::-1])
        side[p[-1]] = (i, p[j:])
    check(len(side) == 2*len(paths), "endpoint overlap")
    for i, p in enumerate(P):
        if i in paths:
            continue
        j = p.index(c)
        for step in (1, -1):
            # New path after cutting the adjacency in the opposite direction.
            opened = [p[(j+step*t) % 9] for t in range(9)]
            if tips(opened) == tips(p):
                stats["blocked_start"] += 1
                continue
            b = opened[-1]
            reverse = set()
            while b in side:
                check(b not in reverse, "chain revisits a vertex")
                owner, branch = side[b]
                if edge(c, branch[1]) == tips(P[owner]):
                    stats["blocked_step"] += 1
                    break
                reverse.add(b)
                b = branch[1]
            else:
                changed = {i: opened}
                both = 0
                for h, row in paths.items():
                    left, right = row[0], row[-1]
                    l, r = side[left][1][1:], side[right][1][1:]
                    changed[h] = ((l if left in reverse else l[::-1]) + [c]
                                  + (r[::-1] if right in reverse else r))
                    both += int(left in reverse and right in reverse)
                yield b, changed, len(reverse), both


def ordinary(P, i, q):
    edges = pairs(q)
    edges.remove(tips(P[i]))  # remove exactly the indexed virtual copy
    return edges


def advance(P, Q, K, pending, c, stats):
    q = len(pending)
    mate = next(x for e in pending if c in e for x in e if x != c)
    options = list(moves(P, Q, c, stats))
    targets = [x for x, *_ in options]
    expected = V - covered(K) - {c, mate}
    check(len(targets) == 2*q-1 and set(targets) == expected, "partner count")
    legal = [o for o in options if o[0] not in covered(pending)]
    check(len(legal) == 1, "tight case must have one legal choice")
    # Check every surviving chain, even if it would hit a pending edge.
    for z, changed, _, _ in options:
        ends = [x for p in changed.values() for x in tips(p)]
        new = K | {edge(c, z)}
        check(len(ends) == len(set(ends)) and set(ends) == covered(new), "bad ends")
        before = Counter(e for i in changed for e in pairs(P[i]))
        after = Counter(new)
        for i, path in changed.items():
            check(len(path) == 9 and set(path) == V, "bad path")
            after.update(ordinary(P, i, path))
        check(before == after, "ordinary edges lost or duplicated")
        stats["surviving_chains"] += 1
    z, changed, length, both = legal[0]
    stats["applied"] += 1
    stats["both_sides"] += both
    stats["longest"] = max(stats["longest"], length)
    return changed, K | {edge(c, z)}


def lift(base, P, M, Q, K):
    # For |V|=2s+1, the final even path uses all nine vertices.
    path = [next(iter(V - covered(M)))]
    for pool in [K, M]*4:
        x = path[-1]
        path.append(next(y for e in pool if x in e for y in e if y != x))
    check(set(path) == V and path[-1] in V - covered(K), "wrong alternating path")
    walks = []
    for i, order in enumerate(base["product"]):
        if i < 4:
            inside = ordinary(P, i, Q[i])
            starts, ends = set(tips(P[i])), set(tips(Q[i]))
        else:
            inside = pairs(path)
            starts, ends = {path[0]}, {path[-1]}
        new = []
        used = set()
        for u, v in pairs(order, True):
            if u < 9 and v == u+9:
                used.add(u)
                new.extend([(u, v), (u+18, v+18)])
            else:
                new.append(edge(u if u < 9 else u+18, v if v < 9 else v+18))
        check(used == starts, "cut differs from prescribed starts")
        new.extend((9+x, 18+x) for x in ends)
        new.extend((t+x, t+y) for t in [9, 18] for x, y in inside)
        walks.append(walk(new, 45))
    check(verify({"G": [list(range(5))], "H": base["H"], "product": walks})
          == (45, 225), "wrong product size")


def main(source):
    txt = Path(source).read_text(encoding="utf-8")
    base = next(k9(txt))
    rows = re.findall(r"^[0-3]&\\texttt\{[0-8]+\}&\\texttt\{([0-8]{9})\}", txt, re.M)
    check(len(rows) == 4, "missing paths")
    P = [list(map(int, row)) for row in rows]
    M, printed = (read_matching(txt, s) for s in ("M", "K"))
    stats, matchings = Counter(), set()
    for order in permutations(sorted(M)):
        for orientation in product((0, 1), repeat=4):
            Q, K = {}, set()
            for j, bit in enumerate(orientation):
                Q, K = advance(P, Q, K, order[j:], order[j][bit], stats)
            lift(base, P, M, Q, K)
            matchings.add(tuple(sorted(K)))
            stats["schedules"] += 1
    check(stats["schedules"] == 384 and len(matchings) == 384, "unexpected count")
    check(tuple(sorted(printed)) in matchings, "printed matching missing")
    print("PASS", dict(stats))
    print("Distinct second matchings", len(matchings))
    print("Verified 384 five-layer decompositions for the printed first round")


if __name__ == "__main__":
    main(sys.argv[1])

