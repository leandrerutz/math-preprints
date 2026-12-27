"""Audit the local exchanges and the insertion independently of assembly.

The constructor supplies the choices P,E,J and Q,K. Here we reconstruct
everything from undirected edge sets, one exchange at a time. We check the
component invariant, actual path endpoints and full products at 3 and 5.
"""
from collections import Counter
from itertools import permutations
from random import Random
import sys

from decompose import odd_plan, auxiliary, four_columns
from tests import complete, cocktail, bipartite, shuffled
from verify import verify


def check(ok, text):
    if not ok:
        raise RuntimeError(text)


def pair(x, y):
    return min(x, y), max(x, y)


def edges(p, close=True):
    return {pair(x, y) for x, y in zip(p, p[1:] + (p[:1] if close else []))}


def trace(links, order):
    """Find every circuit, rejecting repeated edges, loops and wrong degrees."""
    adj = [set() for _ in range(order)]
    for x, y in links:
        check(x != y and y not in adj[x], "loop or parallel output edge")
        adj[x].add(y)
        adj[y].add(x)
    check(all(len(a) == 2 for a in adj), "degree not two")
    unused = set(range(order))
    cycles = []
    while unused:
        start = min(unused)
        path = [start]
        unused.remove(start)
        x = min(adj[start])
        prev = start
        while x != start:
            check(x in unused, "bad component")
            unused.remove(x)
            path.append(x)
            prev, x = x, next(iter(adj[x] - {prev}))
        cycles.append(path)
    return cycles


def cover(rings, H, m, stats):
    n = len(H[0])
    all_orders = [trace(g, m*n) for g in rings]
    check(all(len(z) == 1 for z in all_orders), "disconnected owner")
    cert = {"G": [list(range(m))], "H": H,
            "product": [z[0] for z in all_orders]}
    _, e = verify(cert)
    stats["products"] += 1
    stats["edges"] += e


def directed_paths(forest, starts, ends, n):
    """Recover orientations solely from the required terminal sets."""
    adj = [set() for _ in range(n)]
    for x, y in forest:
        adj[x].add(y)
        adj[y].add(x)
    available = set(range(n))
    exits = set()
    for x in starts:
        prev, here = None, x
        while True:
            check(here in available, "path repeated a vertex")
            available.remove(here)
            onward = adj[here] - {prev}
            if not onward:
                break
            check(len(onward) == 1, "wrong path branching")
            prev, here = here, next(iter(onward))
        exits.add(here)
    check(exits == ends and not available, "path pairing")


def audit(H, rng, stats, branches):
    n, s = len(H[0]), len(H)
    P, E, J = odd_plan(H, rng, branches, True)
    Q, K = auxiliary(P, E, rng, branches, True)
    rings = []
    for p, h in zip(P, H):
        copies = {(n*j+x, n*j+y) for j in (0, 1)
                  for x, y in edges(p, False)}
        copies.update((x, x+n) for x in (p[0], p[-1]))
        copies.update((x+2*n, y+2*n) for x, y in edges(h))
        check(len(trace(copies, 3*n)) == 2, "initial owner")
        rings.append(copies)
    Z = {pair(x+j*n, x+((j+1) % 3)*n) for j in range(3) for x in range(n)}
    rings.append(Z)
    before = n

    def trade(e, r, owner=None):
        nonlocal before
        a, b = n*r, n*((r+1) % 3)
        v = {pair(x+a, x+b) for x in e}
        h = {(z+e[0], z+e[1]) for z in (a, b)}
        check(v <= Z and not h & Z, "dark trade blocked")
        Z.difference_update(v)
        Z.update(h)
        before -= 1
        check(len(trace(Z, 3*n)) == before, "dark merge count")
        stats["dark_steps"] += 1
        if owner is not None:
            L = rings[owner]
            check(h <= L and not v & L, "light trade blocked")
            L.difference_update(h)
            L.update(v)
            check(len(trace(L, 3*n)) == 1, "light failed to connect")
            stats["light_steps"] += 1

    for e in sorted(E):
        trade(e, 0)
    # Begin just after the break in the main cycle, in main cyclic order.
    missing = edges(H[0]) - edges(P[0], False)
    check(len(missing) == 1, "main gap")
    C = H[0]
    cyclic = [pair(x, y) for x, y in zip(C, C[1:] + C[:1])]
    i = cyclic.index(next(iter(missing))) + 1
    for e in cyclic[i:] + cyclic[:i]:
        if e in J and J[e][0] == 0:
            trade(e, J[e][1], 0)
    for e, (owner, ell) in J.items():
        if owner != 0:
            trade(e, ell, owner)
    check(before == 1, "tree incomplete")
    cover(rings, H, 3, stats)

    # Read the actual owners on cut 01 and extend through two new rows.
    def remap(v):
        return v if v < n else v + 2*n

    extended = []
    for i, g in enumerate(rings):
        starts = {u for u, v in g if u < n and v == u+n}
        retained = {(remap(x), remap(y)) for x, y in g
                    if not (x < n and y == x+n)}
        if i < s:
            p, q = P[i], Q[i]
            check(starts == {p[0], p[-1]}, "wrong entrance")
            ends = {q[0], q[-1]}
            forest = edges(q, False)
            forest.remove(pair(p[0], p[-1]))
        else:
            ends = set(range(n)) - {x for e in K for x in e}
            forest = E | K
        directed_paths(forest, starts, ends, n)
        retained.update((x, x+n) for x in starts)
        retained.update((x+2*n, x+3*n) for x in starts)
        retained.update((x+n, x+2*n) for x in ends)
        retained.update((x+j*n, y+j*n) for x, y in forest for j in (1, 2))
        extended.append(retained)
    cover(extended, H, 5, stats)
    stats["plans"] += 1

def normalized(n, rank):
    """Fix the main order. Drop reversal and permutation of other cycles."""
    main = list(range(n))
    marked = edges(main)
    candidates = []
    for p in permutations(range(1, n)):
        if p[0] > p[-1]:
            continue
        row = [0, *p]
        S = edges(row)
        if S & marked:
            continue
        if rank == 2:
            yield [main, row]
        else:
            for prev, T in candidates:
                if not S & T:
                    yield [main, prev, row]
            candidates.append((row, S))


def even_cores():
    for L in range(3, 201):
        rings = [set(), set()]
        for i in range(L):
            v, h = four_columns(i, L)
            for j in range(4):
                a = 4*i+j
                rings[(v >> j) & 1].add(pair(a, 4*i+(j+1) % 4))
                rings[(h >> j) & 1].add(pair(a, (a+4) % (4*L)))
        check(not rings[0] & rings[1], "repeated core edge")
        check(all(len(trace(g, 4*L)) == 1 for g in rings), "even core")
    print("PASS 198 four-layer cores")


if __name__ == "__main__":
    print("Python", sys.version.split()[0])
    even_cores()
    counts, decisions = Counter(), Counter()
    rng = Random(19781227)
    for s, n in [(2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8)]:
        number = 0
        for H in normalized(n, s):
            audit(H, rng, counts, decisions)
            number += 1
        print(f"PASS rank {s}, order {n}, {number} normalized lists", flush=True)
    for s in range(1, 17):
        for H in (complete(s), cocktail(s), bipartite(s), shuffled(s, 3*s+1, rng)):
            audit(H, rng, counts, decisions)
    audit(complete(6), Random(13), counts, decisions)
    print("PASS", dict(counts))
    print("construction counts", dict(decisions))
