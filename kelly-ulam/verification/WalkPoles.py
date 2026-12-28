"""Small exact checks supplementary to WalkMoments.py for Note 25 §§2 and 4.

Place next to WalkMoments.py and run python3 WalkPoles.py, assertions enabled.
Combination of the existing deck recovery implementation with direct tests of
the movable pole formula, quotient homomorphism counting, and weighted stars.
"""
import itertools as it
import math
from collections import Counter, defaultdict
from fractions import Fraction as Q
import random
import WalkMoments as wm


def graphs(n):
    edges = list(it.combinations(range(n), 2))
    if n <= 5:
        seen = set()
        for bitmask in range(1 << len(edges)):
            if bitmask in seen:
                continue
            a = [[0] * n for _ in range(n)]
            for k, (i, j) in enumerate(edges):
                a[i][j] = a[j][i] = (bitmask >> k) & 1
            for p in it.permutations(range(n)):
                seen.add(sum(a[p[i]][p[j]] << k for k, (i, j) in enumerate(edges)))
            yield tuple(map(tuple, a))
    else:
        rng = random.Random(1470 + n)
        for t in (0, 3, 5, 6, 8):
            a = [[0] * n for _ in range(n)]
            for i, j in edges:
                a[i][j] = a[j][i] = int(rng.randrange(8) < t)
            yield tuple(map(tuple, a))


def check(g):
    n = len(g)
    rng = random.Random(251)
    deck = []
    for i in range(n):
        perm = [j for j in range(n) if i != j]
        rng.shuffle(perm)
        deck.append((i, wm.restrict(g, perm)))
    rng.shuffle(deck)
    x, moments = wm.moments([card for i, card in deck])
    x0 = wm.walks(g)
    assert x == [x0[i] for i, card in deck]
    pole_tests = 0
    for k in range(1, n):
        # Obtain Kelly's ordinary induced counts from the cards.
        ordinary = Counter(wm.restrict(card, p) for i, card in deck
                           for p in it.permutations(range(n-1), k))
        for c in (-3, 11):
            direct = defaultdict(Q)
            for p in it.permutations(range(n), k):
                direct[wm.restrict(g, p)] += math.prod(x0[j]/(1+c*x0[j]) for j in p)
            padded = defaultdict(Q)
            for m in range(k, n):
                for (h, exps), w in moments[m].items():
                    if sum(exps) == m:
                        f = wm.restrict(h, range(k))
                        padded[f] += w * Q(c**(m-k), math.factorial(m-k))
            for f, cnt in ordinary.items():
                padded[f] += math.prod(x) * Q(cnt * c**(n-k), n-k)
                padded[f] /= math.prod(1+c*r for r in x)
            assert dict(direct) == dict(padded)
            pole_tests += len(direct)
    # Rooted star joined by an edge to a singleton, allowing all coincidences.
    # The centre has exponent 1. Each ordinary leaf has exponent 1,
    # and one distinguished leaf has exponent 2.
    star_tests = 0
    for r in range(1, n-2):
        direct = sum(x0[i]*sum(x0[j]**2 for j in range(n) if g[i][j])
                     *sum(x0[j] for j in range(n) if g[i][j])**(r-1)
                     for i in range(n))
        total = Q()
        # Canonically order the distinct leaf images by first occurrence.
        for equality in it.product(range(1, r+1), repeat=r):
            seq = tuple(dict.fromkeys(equality))
            if seq != tuple(range(1, len(seq)+1)):
                continue
            e = (1,) + tuple(equality.count(j)+(j==1) for j in seq)
            for (f, exps), w in moments[1+len(seq)].items():
                if exps == e and all(f[0][j] for j in seq):
                    total += w
        assert total == direct
        star_tests += 1
    return pole_tests, star_tests


if __name__ == '__main__':
    counts = [0]*3
    for n in range(3, 8):
        cc = [check(g) for g in graphs(n)]
        row = [len(cc), sum(p for p, q in cc), sum(q for p, q in cc)]
        counts = [a+b for a, b in zip(counts, row)]
        print(n, 'graphs, pole entries, star entries:', *row, flush=True)
    print('Totals', *counts)
