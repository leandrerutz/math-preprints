"""Independent finite tests of the binary-chain assertion in the paper.

The general induction in the paper does not need these checks. This file
checks boundary ranks directly, without invoking the deletion argument.
"""
from itertools import combinations
from random import Random


def supports(h):
    # A column is completely described by the set of occupied rows.
    # Enumerate multiplicities of non-singleton types, then fill singletons.
    sizes = [2*h-i-1 for i in range(h)]
    types = [t for d in range(h, 1, -1) for t in combinations(range(h), d)]

    def generate(i, left, cols):
        if i == len(types):
            yield cols + [(r,) for r in range(h) for _ in range(left[r])]
            return
        S = types[i]
        for n in range(1+min(left[r] for r in S)):
            rem = [v-n if r in S else v for r, v in enumerate(left)]
            yield from generate(i+1, rem, cols + [S]*n)
    for columns in generate(0, sizes, []):
        yield [(row, j) for j, S in enumerate(columns) for row in S]


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def check_array(h, n, conflicts):
    levels = [[()]]
    ranks = [0]
    for size in range(1, h+1):
        faces = [S for S in combinations(range(n), size)
                 if all(e not in conflicts for e in combinations(S, 2))]
        prev = {T: i for i, T in enumerate(levels[-1])}
        boundary = [sum(1 << prev[S[:i] + S[i+1:]] for i in range(size))
                    for S in faces]
        levels.append(faces)
        ranks.append(rank(boundary))
    for j in range(h):
        if ranks[j] + ranks[j+1] != len(levels[j]):
            raise ValueError(f"boundary failure at {h=} {j=}")


def run():
    rng = Random(1978)
    for h in [1, 2, 3]:
        patterns = checks = 0
        for array in supports(h):
            patterns += 1
            n = len(array)
            edges = [(i, j) for i, j in combinations(range(n), 2)
                     if array[i][0] == array[j][0] or array[i][1] == array[j][1]]
            if h <= 2:
                for bits in range(1 << len(edges)):
                    check_array(h, n, {e for i, e in enumerate(edges) if bits >> i & 1})
                    checks += 1
            else:
                check_array(h, n, set(edges))
                checks += 1
                for _ in range(9):
                    partial = set(rng.sample(edges, rng.randrange(len(edges)+1)))
                    check_array(h, n, partial)
                    checks += 1
        print("PASS", h, "rows,", patterns, "patterns,", checks, "graphs")


if __name__ == "__main__":
    run()
