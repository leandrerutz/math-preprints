"""Reproducible checks of both parities, the reduction and adverse inputs."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys
from decompose import decompose
from verify import verify


def complete(s):
    """Walecki on 2s+1 vertices."""
    return [[2*s] + [v for j in range(s)
                     for v in ((i+j) % (2*s), (i-j-1) % (2*s))]
            for i in range(s)]


def cocktail(s):
    """Complete graph on 2s+2 vertices minus a matching."""
    q = 2*s+1
    return [[q, i] + [v for j in range(1, s+1)
                      for v in ((i-j) % q, (i+j) % q)]
            for i in range(s)]


def bipartite(s):
    """Use consecutive pairs of shifts in the complete bipartite graph."""
    return [[v for j in range(2*s) for v in (j, 2*s + (j+2*i) % (2*s))]
            for i in range(s)]

def shuffled(s, n, rng):
    """Sample a simple host, changing its edge set by random path reversals."""
    pool = complete(n//2) if n % 2 else cocktail(n//2-1)
    H = rng.sample(pool, s)
    used = {frozenset((u, v)) for p in H for u, v in zip(p, p[1:]+p[:1])}
    for _ in range(12*n):
        p = rng.choice(H)
        i, j = sorted(rng.sample(range(n), 2))
        a, b, c, d = p[i-1], p[i], p[j], p[(j+1) % n]
        if len({a, b, c, d}) < 4:
            continue
        ac, bd = frozenset((a, c)), frozenset((b, d))
        if ac in used or bd in used:
            continue
        used.remove(frozenset((a, b)))
        used.remove(frozenset((c, d)))
        used.update((ac, bd))
        p[i:j+1] = reversed(p[i:j+1])
    ids = rng.sample(range(n), n)
    result = []
    for p in H:
        offset = rng.randrange(n)
        p = p[offset:] + p[:offset]
        result.append([ids[x] for x in p[::rng.choice((-1, 1))]])
    return result


def run(folder):
    counts, stats = Counter(), Counter()
    examples = []

    def trial(G, H, name, rng=None, save=False):
        cert = decompose(G, H, rng, stats, audit=True)
        nv, ne = verify(cert)
        counts["cases"] += 1
        counts["vertices"] += nv
        counts["edges"] += ne
        counts[name] += 1
        if save:
            examples.append(cert)
        return cert

    def cycle(m):
        return [list(range(m))]

    base = trial(cycle(3), complete(4), "control", save=True)
    # A frozen preferred seed plus a deterministic fallback across Python versions.
    from decompose import odd_plan
    for seed in [13, *range(2000)]:
        check = Counter()
        odd_plan(complete(6), Random(seed), check, True)
        if check["one_hit"]:
            break
    else:
        raise ValueError("targeted last-move case not reproduced on this Python version")
    print("last-move regression seed", seed)
    trial(cycle(7), complete(6), "rare", Random(seed), save=True)

    # Structured odd-order hosts and both parities.
    rng = Random(26123)
    for m in range(3, 14):
        for s in range(1, 13):
            for r in (s, 2*s, 3*s, 4*s):
                H = rng.sample(complete(r), s)
                trial(cycle(m), H, "initial", rng)
    print("first batch", dict(counts), flush=True)

    # Revisit the requested range with a different sample for every length.
    rng = Random(1978)
    for n in range(9, 21):
        for m in range(3, 25, 2):
            trial(cycle(m), shuffled(4, n, rng), "rank_four",
                  save=(n == 20 and m == 7))

    # Odd and even primary cycles, dense and sparse hosts, small and large
    # excess, alternating between deterministic and random legal choices.
    for s in (1, 2, 3, 4, 5, 6, 8, 11, 15, 20, 32):
        for d in (1, 2, 3, 4, 7, s, 2*s+1, 4*s+3):
            for m in (3, 4, 5, 6, 7, 8):
                H = shuffled(s, 2*s+d, rng)
                trial(cycle(m), H, "shuffled", rng if d % 2 else None,
                      save=(s == 6 and d == 7 and m in (4, 5)))
    print("host samples", dict(counts), flush=True)

    for s in range(1, 14):
        for m in (3, 4, 5, 6, 9, 12):
            for H in (complete(s), cocktail(s), bipartite(s)):
                trial(cycle(m), H, "structured", rng,
                      save=(s == 5 and m == 6 and len(H[0]) == 20))

    # The balanced grouping argument, both orders of the factors, with
    # varied vertex labels and unequal groups. Check each whole product.
    for r, s in ((2, 2), (2, 3), (2, 7), (2, 11), (2, 15), (3, 5),
                 (3, 11), (3, 17), (4, 4), (5, 9), (6, 13)):
        for a in range(1, 5):
            for b in (1, 2, 3, s+4):
                G = shuffled(r, 2*r+a, rng)
                H = shuffled(s, 2*s+b, rng)
                trial(G, H, "mixed", save=(r, s, a, b) == (2, 11, 1, 3))
                trial(H, G, "reversed", rng, save=(r, s, a, b) == (3, 5, 2, 2))

    # Two long-cycle insertions and one stress test on many light classes.
    for m in (101, 102):
        trial(cycle(m), shuffled(6, 23, rng), "long", rng)
    trial(cycle(3), complete(56), "large", rng)
    trial(cycle(4), cocktail(56), "large", rng)

    keys = ("zero", "one_isolate", "one_hit", "one_other", "many", "odd_single",
            "even_odd_core", "even_even_core", "both_halves", "parallel_virtual",
            "shifted_main_edge")
    if min(stats[k] for k in keys) == 0:
        raise ValueError("branch missing")

    # Negative controls for the checker, with a row still a permutation in
    # the edge-only corruption.
    def must_reject(bad):
        try:
            verify(bad)
        except ValueError:
            counts["rejected"] += 1
            return
        raise ValueError("corruption accepted")

    bad = json.loads(json.dumps(base))
    bad["product"][0][2] = bad["product"][0][1]
    must_reject(bad)
    bad = json.loads(json.dumps(base))
    p = bad["product"][0]
    p[1], p[2] = p[2], p[1]
    must_reject(bad)
    bad = json.loads(json.dumps(base))
    bad["product"][1] = bad["product"][0][:]
    must_reject(bad)
    bad = json.loads(json.dumps(base))
    bad["H"][1] = bad["H"][0][:]
    must_reject(bad)
    bad = json.loads(json.dumps(base))
    bad["product"].pop()
    must_reject(bad)

    print("PASS", dict(counts))
    print("construction counts", dict(stats))
    print("certificates", len(examples))
    if folder is not None:
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "examples.json").write_text(json.dumps(examples)+"\n")
        data = {"G": base["G"], "H": base["H"]}
        (folder / "input.json").write_text(json.dumps(data)+"\n")
    return counts, stats


if __name__ == "__main__":
    print("Python", sys.version.split()[0])
    run(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
