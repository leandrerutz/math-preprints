"""Hamilton decompositions of Cartesian products, constructive proof companion.

Input JSON: {"G": [[...], ...], "H": [[...], ...]}. Each inner list is a
cyclic order on the consecutive integers from zero. Do not repeat the start.

Run: python3 decompose.py input.json output.json
See verify.py for a separate checker. Only Python's standard library is used.
"""
from collections import Counter
import json
import sys


def need(test, message):
    if not test:
        raise ValueError(message)


def edge(x, y):
    return min(x, y), max(x, y)


def links(seq, closed=False):
    for x, y in zip(seq, seq[1:]):
        yield edge(x, y)
    if closed:
        yield edge(seq[0], seq[-1])


def is_order(path, n):
    return len(path) == n and set(path) == set(range(n))


def validate(cycles):
    need(isinstance(cycles, list) and cycles and all(isinstance(p, list) for p in cycles)
         and len(cycles[0]) >= 3, "invalid input size")
    n = len(cycles[0])
    all_links = set()
    for path in cycles:
        need(all(type(x) is int for x in path) and is_order(path, n),
             "invalid input permutation")
        for e in links(path, True):
            need(e not in all_links, "factor is not simple")
            all_links.add(e)
    return n


def walk(ring, n):
    adjacency = [[] for _ in range(n)]
    for x, y in ring:
        adjacency[x].append(y)
        adjacency[y].append(x)
    need(all(len(a) == 2 for a in adjacency), "product degree")
    answer = []
    prev, now = -1, 0
    while not answer or now != 0:
        need(len(answer) < n, "invalid circuit")
        answer.append(now)
        a, b = adjacency[now]
        prev, now = now, a if a != prev else b
    need(is_order(answer, n), "split circuit")
    return answer


def components(n, forest):
    """Return a component label per vertex, rejecting any circuit."""
    p = list(range(n))

    def find(v):
        while p[v] != v:
            p[v] = p[p[v]]
            v = p[v]
        return v

    for a, b in forest:
        i, j = find(a), find(b)
        need(i != j, "cycle in the proposed forest")
        p[i] = j
    return [find(i) for i in range(n)]


def linear(n, forest):
    adj = [[] for _ in range(n)]
    for x, y in forest:
        adj[x].append(y)
        adj[y].append(x)
    degree = list(map(len, adj))
    need(max(degree) <= 2, "path degree exceeded")
    seen = set()
    result = []
    for v in range(n):
        if degree[v] >= 2 or v in seen:
            continue
        path = []
        while v is not None:
            seen.add(v)
            path.append(v)
            v = next((w for w in adj[v] if w not in seen), None)
        result.append(path)
    need(len(seen) == n and len(forest) == n - len(result), "not a path forest")
    return result, degree


def select(cycles, starts, forbidden=(), rng=None):
    """Find a transversal in the selection lemma by finite exact search.

    Rows are starts. The two other resources are colors and destinations.
    An explicit stack avoids a rank-dependent recursion limit.
    """
    k = len(cycles)
    need(len(starts) == len(set(starts)) == k, "row count")
    blocked = set(forbidden)
    options = []
    for x in starts:
        blocked.add(x)
        row = []
        for j, C in enumerate(cycles):
            pos = C.index(x)
            for y in (C[pos-1], C[(pos+1) % len(C)]):
                if y not in blocked:
                    row.append((j, y))
        options.append(row)
    stack = [({}, set(), set())]
    while stack:
        choices, used, ends = stack.pop()
        if len(choices) == k:
            return [choices[i] for i in range(k)]
        candidates = []
        for i, row in enumerate(options):
            if i not in choices:
                possible = [(j, y) for j, y in row if j not in used and y not in ends]
                candidates.append((len(possible), i, possible))
        _, i, possible = min(candidates)
        if rng is not None:
            rng.shuffle(possible)
        for j, y in reversed(possible):
            stack.append(({**choices, i: (j, y)}, used | {j}, ends | {y}))
    raise ValueError("selection failed")


def ordered_arcs(H, rng):
    """X is a block of the main cycle. The arcs end at later starts or in Y."""
    k = len(H) - 1
    X, Y = H[0][:k], H[0][k:]
    banned = Y[:2]
    starts = X[::-1]
    choices = select(H[1:], starts, banned, rng)
    need({j for j, y in choices} == set(range(k)), "arc colors")
    need(len({y for j, y in choices}) == k, "arc heads")
    F = {}
    direction = {}
    for i, (x, (j, y)) in enumerate(zip(starts, choices)):
        e = edge(x, y)
        need(y not in starts[:i+1] and y not in banned, "arc direction")
        need(e in set(links(H[j+1], True)), "arc owner")
        F[e] = j+1
        direction[j+1] = (x, y)
    forests, degree = linear(len(H[0]), F)
    paths = [p if p[0] in X else p[::-1] for p in forests if len(p) > 1]
    need(all(p[-1] in Y and set(p[:-1]) <= set(X) for p in paths),
         "a marked path is not as prescribed")
    if rng is not None:
        rng.shuffle(paths)
    return X, Y, F, direction, paths, degree


class Pivot:
    """Open cycles with protected links as in the pivot lemma.

    Each row in cycles is a cyclic vertex order. A closing virtual edge in
    the second application is individually protected by its row index.
    """

    def __init__(self, cycles, protect, rng, stats, audit, virtual=False):
        self.cycles = cycles
        self.n = len(cycles[0])
        self.protect = protect
        self.rng = rng
        self.stats = stats
        self.audit = audit
        self.virtual = virtual
        self.active = {}
        self.M = set()
        self.free = set(range(self.n))
        self.base = Counter(e for C in cycles for e in links(C, True))

    def verify_state(self):
        actual = Counter(self.M)
        ends = []
        for i, C in enumerate(self.cycles):
            P = self.active.get(i, C)
            need(is_order(P, self.n), "lost a vertex")
            row = set(links(P, i not in self.active))
            need(self.protect[i] <= row, "lost a protected edge")
            actual.update(row)
            if i in self.active:
                ends.extend((P[0], P[-1]))
        need(actual == self.base, "pivot edge count")
        need(len(self.M) == len(self.active), "matching size")
        need(sorted(ends) == sorted(x for e in self.M for x in e)
             == sorted(set(range(self.n)) - self.free), "endpoint pairing")

    def step(self, c, targets, allowed, force=None):
        """Use any specified subset of the unopened cycles as possible starts."""
        need(c in self.free and c not in targets and targets <= self.free,
             "bad free set")
        need(set(allowed).isdisjoint(self.active), "cycle already opened")
        nxt, split = {}, {}
        losses = 0
        for i, p in self.active.items():
            pos = p.index(c)
            split[i] = pos
            need(0 < pos < self.n-1, "pivot was a path end")
            for x, w in [(p[0], p[pos-1]), (p[-1], p[pos+1])]:
                need(x not in nxt, "endpoint repeated")
                if edge(c, w) in self.protect[i]:
                    nxt[x] = None
                    losses += 1
                else:
                    nxt[x] = w
        seen = set()
        choices = []
        terminals = set()
        for i in allowed:
            C = self.cycles[i]
            pos = C.index(c)
            for a in (-1, 1):
                start = v = C[(pos+a) % self.n]
                if edge(c, start) in self.protect[i]:
                    losses += 1
                    continue
                chain = []
                while v in nxt:
                    need(v not in seen, "chain collision")
                    seen.add(v)
                    chain.append(v)
                    v = nxt[v]
                if v is None:
                    continue
                need(v in self.free and v != c and v not in terminals,
                     "terminal collision")
                terminals.add(v)
                if v in targets and (force is None or start == force):
                    choices.append((len(chain), i, pos, a, v, chain))
        need(len(terminals) >= 2*len(allowed) - losses, "pivot count")
        need(choices, "no acceptable pivot")
        if self.rng is None:
            length, i, pos, a, v, chain = min(choices)
        else:
            length, i, pos, a, v, chain = self.rng.choice(choices)
        used = set(chain)
        for j, p in list(self.active.items()):
            h = split[j]
            left, right = p[:h], p[h+1:]
            if p[0] in used:
                left.reverse()
            if p[-1] in used:
                right.reverse()
            if p[0] in used and p[-1] in used:
                self.stats["both_halves"] += 1
            self.active[j] = left + [c] + right
        C = self.cycles[i]
        self.active[i] = [C[(pos-a*h) % self.n] for h in range(self.n)]
        self.M.add(edge(c, v))
        self.free.difference_update((c, v))
        phase = "aux" if self.virtual else "primary"
        self.stats[phase+"_pivots"] += 1
        self.stats[phase+"_reversals"] += length
        if self.audit:
            self.verify_state()
        return v

    def finish(self):
        self.verify_state()
        return [self.active[j] for j in range(len(self.cycles))], self.M

def odd_plan(H, rng, stats, audit):
    """Match the first two layers, then complete the switching tree."""
    n, s = len(H[0]), len(H)
    d, k = n-2*s, s-1
    X, Y, F, _, paths, degree = ordered_arcs(H, rng)
    u = Y[0]
    R = k - len(paths)
    roots = [x for x in Y if not degree[x]]
    need(len(roots) == d+2+R and roots[0] == u, "initial roots")
    spare = set(roots[:R])
    protect = [set() for _ in H]
    for e, j in F.items():
        protect[j].add(e)
    P = Pivot(H, protect, rng, stats, audit)

    def advance(c, targets):
        allowed = [i for i in range(1, s) if i not in P.active]
        v = P.step(c, targets, allowed)
        if audit:
            components(n, [*F, *P.M])
        return v

    # Phase one. Attach each positive F-path to a rooted component.
    pending = {x for p in paths for x in p}
    for path in paths:
        advance(path[-1], P.free - pending - spare)
        pending.difference_update(path)

    ids = components(n, [*F, *P.M])
    need(len(set(ids)) == len(roots) == len({ids[x] for x in roots}),
         "rooting invariant")
    parts = {ids[x]: [] for x in roots[R:]}
    for x in sorted(P.free - spare):
        parts[ids[x]].append(x)
    need(len(parts) == d+2 and sum(map(len, parts.values())) == d+2+R
         and all(any(degree[x] <= 1 for x in A) for A in parts.values()),
         "free sites after rooting")

    # Phase two. Open all remaining non-main cycles. Record where to open C.
    main_site = u
    force = X[-1] if X else Y[-1]
    if not k:
        stats["odd_single"] += 1
    elif R >= 2:
        stats["many"] += 1
        part = min(parts.values(), key=len)
        need(len(part) <= R-1, "wrong averaging bound")
        c = next(x for x in part if degree[x] <= 1)
        advance(c, P.free - set(part) - spare)
        for c in roots[1:R]:
            advance(c, P.free - spare)
            spare.remove(c)
    elif R == 1:
        ones = [A[0] for A in parts.values() if len(A) == 1]
        need(len(ones) == d+1, "unit surplus count")
        bare = [x for x in ones if not degree[x]]
        if bare:
            stats["one_isolate"] += 1
            c = bare[0]
            advance(c, P.free - {c, u})
        else:
            c = ones[0]
            if advance(c, P.free - {c}) == u:
                stats["one_hit"] += 1
                main_site, force = ones[1], None
            else:
                stats["one_other"] += 1
    else:
        stats["zero"] += 1
        main_site, force = paths[-1][0], None

    # Last pivot. The opening is incident to X even if its physical matching
    # edge has a different second end.
    ids = components(n, [*F, *P.M])
    need(all(x == main_site or ids[x] != ids[main_site] for x in P.free),
         "main site has a competing terminal")
    need(main_site in P.free and degree[main_site] <= 1, "illegal main site")
    P.step(main_site, P.free - {main_site}, [0], force=force)
    orders, E = P.finish()
    need(not X or {orders[0][0], orders[0][-1]} & set(X), "wrong main opening")
    if edge(orders[0][0], orders[0][-1]) not in E:
        stats["shifted_main_edge"] += 1

    # Scan Y from left to right. When the current part loses its last
    # future root, merge on the first edge leaving it. A merge restores
    # a future root in every part, including the newly combined part.
    ids = components(n, [*E, *F])
    need(len(set(ids)) == len({ids[x] for x in roots}) == d+1, "missing root")
    pending_roots = set(roots)
    J = {}
    at = {}
    label = 1
    for a, b in zip(Y, Y[1:]):
        if audit:
            intact = {ids[t] for t in pending_roots}
            need(set(ids) <= intact | {ids[a]}, "lost a future root")
        pending_roots.discard(a)
        if ids[a] == ids[b] or any(ids[t] == ids[a] for t in pending_roots):
            continue
        e = edge(a, b)
        need(e not in E and e not in F and e not in J, "mark collision")
        J[e] = (0, label)
        for x in e:
            need(not degree[x] or x not in at, "two main marks at a terminal")
            at[x] = label
        label = 3-label
        ids = components(n, [*E, *F, *J])
        if audit:
            need({ids[t] for t in pending_roots} == set(ids), "merge lost a root")
    need(len(J) == d and len(set(ids)) == 1, "scan incomplete")
    for p in paths:
        label = 3-at.get(p[-1], 2)
        for a, b in zip(p[:0:-1], p[-2::-1]):
            e = edge(a, b)
            J[e] = (F[e], label)
            label = 3-label
    need(len(set(components(n, [*E, *J]))) == 1, "not a tree")
    for ell in (1, 2):
        used = [x for e in J if J[e][1] == ell for x in e]
        need(len(used) == len(set(used)), "two trades at the same port")
    return orders, E, J


def auxiliary(orders, E, rng, stats, audit):
    """Open the virtual closures while keeping the marked links protected."""
    n = len(orders[0])
    protect = [{edge(p[0], p[-1])} for p in orders]
    P = Pivot(orders, protect, rng, stats, audit, virtual=True)
    stats["parallel_virtual"] += sum(a-1 for a in P.base.values())
    for q in range(len(orders), 0, -1):
        paths, _ = linear(n, [*E, *P.M])
        pending = [p for p in paths if len(p) == 2]
        need(len(pending) == q and all(len(p) == 2 or len(p) % 2 for p in paths),
             "auxiliary path invariant")
        c = pending[0][0] if rng is None else rng.choice(rng.choice(pending))
        blocked = {x for p in pending for x in p}
        allowed = [i for i in range(len(orders)) if i not in P.active]
        P.step(c, P.free - blocked, allowed)
    Q, K = P.finish()
    paths, _ = linear(n, [*E, *K])
    need(all(len(p) % 2 for p in paths), "odd number of edges in a path")
    return Q, K


def odd_cycles(H, m, rng, stats, audit):
    n, s = len(H[0]), len(H)
    P, E, J = odd_plan(H, rng, stats, audit)
    Q, K = auxiliary(P, E, rng, stats, audit)
    rings = [[] for _ in range(s+1)]

    def place(r, e, owner):
        x, y = e
        rings[owner].append((r*n+x, r*n+y))

    for r, label in [(0, 2), (m-2, 1)]:
        for e in E:
            place(r, e, s)
        for i, p in enumerate(P):
            for e in links(p):
                need(e not in J or J[e][0] == i, "unprotected mark")
                place(r, e, s if J.get(e) == (i, label) else i)
    for i, C in enumerate(H):
        for e in links(C, True):
            place(m-1, e, s if e in J else i)

    # The two extra layers of each insertion use identical undirected paths.
    for r in range(1, m-2):
        for e in E | K:
            place(r, e, s)
        for i, p in enumerate(Q):
            marked = edge(P[i][0], P[i][-1])
            for e in links(p):
                if e != marked:
                    place(r, e, i)
    for r in range(m):
        if r < m-2:
            rows = P if r % 2 == 0 else Q
            cut = {x: i for i, p in enumerate(rows) for x in (p[0], p[-1])}
        else:
            cut = {x: j for e, (j, label) in J.items()
                   if label == r-m+3 for x in e}
        for x in range(n):
            rings[cut.get(x, s)].append((r*n+x, ((r+1) % m)*n+x))
    return [walk(edges, m*n) for edges in rings]

def four_columns(i, L):
    """Masks for verticals at column i and horizontals to the next column.
    Bit j set means red, and clear means blue.
    """
    if i == 0:
        return 5, 12
    if i == 1:
        return (3, 9) if L % 2 else (10, 3)
    return 6, 3 if (L-i) % 2 else 9


def even_cycles(H, m, rng, stats, audit):
    n, s = len(H[0]), len(H)
    X, Y, F, arcs, paths, _ = ordered_arcs(H, rng)
    L = len(Y)
    stats["even_odd_core" if L % 2 else "even_even_core"] += 1
    red, blue = 0, s
    rings = [[] for _ in range(s+1)]
    row = [0, 1, m-2, m-1]

    def place(r, e, owner):
        x, y = e
        rings[owner].append((r*n+x, r*n+y))

    def vertical(r, x, owner):
        rings[owner].append((r*n+x, ((r+1) % m)*n+x))

    def color(mask, r):
        return red if (mask >> r) & 1 else blue

    # Non-main zigzags. The cut between old rows 1 and 2 is added later.
    for i, (tail, head) in arcs.items():
        for r in range(4):
            for e in links(H[i], True):
                if e != edge(tail, head):
                    place(row[r], e, i)
        vertical(0, head, i)
        vertical(m-2, head, i)
        vertical(m-1, tail, i)

    # Replace the wrap link by the entire X block. At a terminal, the two
    # removed verticals are each replaced by a detour to its path's source.
    terminals = {p[-1] for p in paths}
    for i, x in enumerate(Y):
        V, B = four_columns(i, L)
        span = [x, Y[i+1]] if i+1 < L else [x] + X + [Y[0]]
        for r in range(4):
            for e in links(span):
                place(row[r], e, color(B, r))
            if r == 1:
                need(color(V, r) == (blue if i == 0 else red), "wrong cut")
            elif x not in terminals or r not in (0, 2):
                vertical(row[r], x, color(V, r))
    for p in paths:
        for r, owner in [(0, blue), (2, red)]:
            for e in links(p):
                place(row[r], e, owner)
                place(row[r+1], e, owner)
            vertical(row[r], p[0], owner)

    # The insertion paths use the selected links, with one further main link.
    extra = {**arcs, blue: (Y[0], Y[1])}
    for r in range(2, m-2):
        for i, (a, b) in extra.items():
            C = H[0 if i == blue else i]
            for e in links(C, True):
                place(r, e, red if e == edge(a, b) else i)
    for r in range(1, m-2):
        cut = {ab[(r-1) % 2]: i for i, ab in extra.items()}
        need(len(cut) == s, "insertion endpoints")
        for x in range(n):
            vertical(r, x, cut.get(x, red))
    return [walk(edges, m*n) for edges in rings]


def decompose(G, H, rng=None, stats=None, audit=False):
    """Both factors may have any positive rank. Preserve the user's coordinates."""
    m, n = validate(G), validate(H)
    if stats is None:
        stats = Counter()
    flipped = len(G) > len(H)
    A, B = (H, G) if flipped else (G, H)
    r = len(A)
    out = []
    for i, cycle in enumerate(A):
        group = B[i::r]
        engine = odd_cycles if len(cycle) % 2 else even_cycles
        orders = engine(group, len(cycle), rng, stats, audit)
        size = len(group[0])
        for order in orders:
            result = []
            for v in order:
                row, y = divmod(v, size)
                a, b = cycle[row], y
                result.append(b*n+a if flipped else a*n+b)
            need(is_order(result, m*n), "wrong coordinates")
            out.append(result)
    return {"G": G, "H": H, "product": out}


def main():
    from verify import verify
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 decompose.py input.json output.json")
    with open(sys.argv[1], encoding="utf-8") as file:
        data = json.load(file)
    stats = Counter()
    cert = decompose(data["G"], data["H"], stats=stats, audit=True)
    v, e = verify(cert)
    with open(sys.argv[2], "w", encoding="utf-8") as output:
        json.dump(cert, output)
        output.write("\n")
    print(f"PASS {len(cert['product'])} cycles, {v} vertices, {e} edges")


if __name__ == "__main__":
    main()
