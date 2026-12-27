"""Audit every normalized Hamilton decomposition of K9 with fixed first cycle.

The input enumeration works with subsets of the 36 unordered edges. It
keeps both rotations of the main input labels and their reflections
when they give different remaining cycle sets. It never uses the
selection routine or the constructed product to prune an input.
"""
from collections import Counter
from itertools import combinations, permutations
from random import Random
import sys
from decompose import decompose
from verify import verify
from transitions import audit


def families():
    n = 9
    edge_id = {frozenset(e): 1 << i for i, e in enumerate(combinations(range(n), 2))}

    def mask(path):
        return sum(edge_id[frozenset((a, b))]
                   for a, b in zip(path, path[1:] + path[:1]))

    main = list(range(n))
    omit = mask(main)
    target = (1 << len(edge_id)) - 1 - omit
    candidates = {}
    for p in permutations(range(1, n)):
        if p[0] > p[-1]:
            continue
        row = [0, *p]
        m = mask(row)
        if not (m & omit):
            if m in candidates:
                raise ValueError("two different normalized cycles have the same edges")
            candidates[m] = row
    masks = sorted(candidates)
    print("candidate cycles avoiding the fixed one", len(masks), flush=True)
    for a, b in combinations(masks, 2):
        if a & b:
            continue
        c = target ^ a ^ b
        if b < c and c in candidates:
            yield [main, candidates[a], candidates[b], candidates[c]]


def by_neighbourhood(cert, m):
    """For a cycle times K9, check both neighbours received from every tour."""
    if cert["G"] != [list(range(m))] or len(cert["product"]) != 5:
        raise ValueError("wrong host or number of tours")
    pending = {}
    for i in range(m):
        for x in range(9):
            u = i * 9 + x
            pending[u] = {i*9 + y for y in range(9) if x != y}
            pending[u].update({((i+1) % m)*9+x, ((i-1) % m)*9+x})
    for tour in cert["product"]:
        if len(tour) != len(pending) or set(tour) != set(pending):
            raise ValueError("missed a vertex")
        for i, u in enumerate(tour):
            pending[u].remove(tour[i-1])
            pending[u].remove(tour[(i+1) % len(tour)])
    if any(pending.values()):
        raise ValueError("leftover neighbour")


def run():
    print("Python", sys.version.split()[0])
    stats, transitions, choices = Counter(), Counter(), Counter()
    rng = Random(1978009)
    for H in families():
        stats["inputs"] += 1
        for m in (3, 4, 5, 6):
            cert = decompose([list(range(m))], H, rng, choices, audit=True)
            _, count = verify(cert)
            by_neighbourhood(cert, m)
            stats["direct_products"] += 1
            stats["direct_edges"] += count
        audit(H, rng, transitions, choices)
        if stats["inputs"] % 1000 == 0:
            print("inputs", stats["inputs"], flush=True)
    print("PASS", dict(stats))
    print("separately rebuilt", dict(transitions))
    print("construction counts", dict(choices))


if __name__ == "__main__":
    run()

