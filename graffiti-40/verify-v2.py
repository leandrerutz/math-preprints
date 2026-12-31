#!/usr/bin/env python3
"""Verification for Rutz, Graffiti.pc Conjecture 40, version 2.

Run without arguments for the finite state check and formula fingerprints.
Use --prove to generate DRAT proofs and have DRAT-trim verify them.
All CNFs encode possible counterexamples. A satisfiable or unchecked case
is an error. This software does not certify the graph-theoretic reductions.
"""

import argparse
import hashlib
import subprocess
from functools import lru_cache
from itertools import chain, combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

choose = combinations


def rotations():
    """Check all allowed transitions in the maximum-degree-four argument."""
    rows = [
        "00000 00100 00101 10100",
        "00110 01100 01101 10000 10101 10110 11100 20000 20100",
        "01110 11110 20110",
    ]
    H = {tuple(map(int, w)): h for h, row in enumerate(rows) for w in row.split()}
    count = 0
    for (z, u, s, F, T), h in H.items():
        for e, l, r in product(range(3), range(2), range(2)):
            if e + z > 2 or e + l + r > 2 or (e and (u or T)) or (l and (z or u or F)):
                continue
            new = (e, r, bool(s or r), bool(F or (r and z)), bool(l and s))
            assert H[new] >= h + e + l + r - 1
            count += 1
    assert count == 55
    print("55 transitions verified.", flush=True)


def insertion(n, canon=False, full=False, strict=False):
    # X is the fixed path 0,...,n-1=r.  q=n represents the first vertex
    # of the other path, with all possible destinations of its prefixes.
    U = range(n + 1)
    X = range(n)
    R = range(n - 1)
    q = n
    r = n - 1
    top = (n + 1) ** 2
    clauses = []

    def new():
        nonlocal top
        top += 1
        return top

    def edge(i, j):
        return 1 + i * (n + 1) + j

    def add(*clause):
        clauses.append(clause)

    for i in U:
        add(edge(i, i))
    for i in R:
        add(edge(i, i + 1))
    for j in U:
        if j != r:
            add(-edge(r, j))
    # The other path has some exit to X, and no direct insertion works.
    add(*[edge(q, j) for j in X])
    add(-edge(q, 0))
    for i in R:
        add(-edge(i, q), -edge(q, i + 1))
    # Reify one implication per witness. The omitted reverse implications
    # can be satisfied by setting each flag to the true condition.
    for k in range(2, n + 2):
        for S in choose(U, k):
            flags = []
            for i in (*R, q):
                f = new()
                for x in S:
                    add(-f, *[edge(i, j) for j in S if j != x])
                flags.append(f)
            if full:
                # The single-marker case. At least k-1 of all n rows.
                for J in choose(flags, n - k + 2):
                    add(*J)
            else:
                # If q's list hits S twice the test is vacuous.
                # Otherwise at least k-1 of the n-1 old rows must hit twice.
                for J in choose(flags[:-1], n - k + 1):
                    add(flags[-1], *J)
    if strict:
        assert full
        # Used only for a minimum-order counterexample to the one-free assertion.
        for k in range(1, n):
            for I in choose((*R, q), k):
                rest = [j for j in U if j not in I]
                for x in rest:
                    add(*(edge(i, j) for i in I for j in rest if j != x))
    if canon:
        # Among the path orders of X ending at r choose the lex largest
        # sequence of pairs (q reaches this vertex, this vertex reaches q).
        # Swapping consecutive intervals [i,j), [j,k) gives these necessary
        # conditions based just on the first new vertex.
        for i, j, k in choose(X, 3):
            block = ([-edge(i - 1, j)] if i else []) + [
                -edge(k - 1, i),
                -edge(j - 1, k),
            ]
            a, b, c, d = edge(q, i), edge(i, q), edge(q, j), edge(j, q)
            add(*block, a, -c)
            add(*block, a, c, b, -d)
            add(*block, -a, -c, b, -d)

    # A true reachability variable is forced for every path covering
    # exactly S and ending at j. The root is needed only at the end.
    @lru_cache(None)
    def path(S, j):
        return new()

    allbits = (1 << (n + 1)) - 1
    for S in range(1, allbits + 1):
        if S >> r & 1 and S != allbits:
            continue
        for j in U:
            if not S >> j & 1 or (S >> r & 1 and j != r):
                continue
            if S == 1 << j:
                add(path(S, j))
            if j == r:
                add(-path(S, j))
            for i in U:
                if i != j and S >> i & 1:
                    add(-edge(i, j), -path(S ^ (1 << j), i), path(S, j))
    return top, clauses


def extended(n):
    top, C = insertion(n, True, False, False)
    U = range(n + 1)
    X = range(n)
    R = range(n - 1)
    q = n

    def new():
        nonlocal top
        top += 1
        return top

    def edge(i, j):
        return 1 + i * (n + 1) + j

    def add(*clause):
        C.append(clause)

    # A singleton B has the ordinary one-free condition.
    for j in X:
        add(*[edge(q, k) for k in X if j != k])
    # If i and w are marked, they cannot both lie in a test set.
    # After contracting i -> i+1, the removed row must still have
    # a tested pair away from i+1. If i is marked this needs an
    # unmarked neighbor distinct from i and i+1.
    for i in R:
        extra = [j for j in U if j != i and j != i + 1]
        add(*(edge(i, j) for j in extra))
        usable = []
        for j in extra:
            if j == q:
                continue
            u = new()
            usable.append(u)
            add(-u, edge(i, j))
            add(-u, -edge(q, j))
        add(-edge(q, i), *usable)
    return top, C


def bits(S):
    while S:
        yield (S & -S).bit_length() - 1
        S &= S - 1


def split(n):
    q = n
    r = n - 1
    A = range(n)
    U = range(n + 1)
    R = range(n - 1)
    top = n * (n + 1)
    clauses = []

    def new():
        nonlocal top
        top += 1
        return top

    def add(*clause):
        clauses.append(clause)

    def edge(i, j):
        return 1 + i * (n + 1) + j

    for i in R:
        add(edge(i, i + 1))
    for j in U:
        add(edge(r, j))

    # True p(S,i) means some spanning path in S starts at i
    # and can append q. True c(S,i) means a path starting i
    # spanning S and ending at its least member.
    @lru_cache(None)
    def p(S, i):
        return new()

    @lru_cache(None)
    def c(S, i):
        return new()

    cycle = {}
    H = [[new() for i in A] for x in A]
    allbits = (1 << n) - 1
    for S in range(1, allbits + 1):
        m = next(bits(S))
        cycle[S] = new()
        if S == 1 << m:
            add(-edge(m, q), p(S, m))
            add(c(S, m))
            add(-edge(m, m), cycle[S])
            continue
        for i in bits(S):
            for j in bits(S ^ (1 << i)):
                add(-edge(i, j), -p(S ^ (1 << i), j), p(S, i))
                if i != m:
                    add(-edge(i, j), -c(S ^ (1 << i), j), c(S, i))
                else:
                    add(-edge(m, j), -c(S, j), cycle[S])
    for S in range(1, allbits):
        for x in bits(S):
            for i in bits(allbits ^ S):
                add(-cycle[S], -p(allbits ^ S, i), H[x][i])
    # Any S with at most one element of S minus q outside H_x
    # for every x must have at least |S|-1 double rows.
    for k in range(2, n + 2):
        for S in choose(U, k):
            rows = []
            for i in R:
                f = new()
                rows.append(f)
                for a in S:
                    add(-f, *(edge(i, j) for j in S if j != a))
            escapes = []
            for x in A:
                w = new()
                escapes.append(w)
                for a in S:
                    if a != q:
                        add(-w, *(-H[x][j] for j in S if j != q and j != a))
            for J in choose(rows, n - k + 1):
                add(*escapes, *J)
    return top, clauses


def profiles(m, k):
    def parts(n, p=1, r=None):
        if not n:
            yield ()
        if r == 0:
            return
        for i in range(p, n + 1):
            for P in parts(n - i, i, None if r == None else r - 1):
                yield (i,) + P

    for z in range(2, m - k + 1):
        for Z in parts(z, 2):
            for P in parts(m - k - z, 1, k):
                yield (Z, (0,) * (k - len(P)) + P)


def nodes(Z, P):
    a = 0
    C = []
    D = []
    for z in Z:
        C.append(tuple(range(a, a + z)))
        a += z
    for p in P:
        D.append(tuple(range(a, a + p + 1)))
        a += p + 1
    return C, D


def symmetries(Z, P):
    # All automorphisms of the selected path-cycle cover.
    C, D = nodes(Z, P)

    def splits(L):
        if not L:
            yield ()
            return
        for i, X in enumerate(L):
            if len(X) > len(L[0]):
                break
            for rest in splits(L[:i] + L[i + 1 :]):
                yield (X,) + rest

    V = tuple(chain(*C, *D))
    for C0 in splits(C):
        for D0 in splits(D):
            for offsets in product(*(range(n) for n in Z)):
                C1 = [Q[a:] + Q[:a] for a, Q in zip(offsets, C0)]
                pi = tuple(chain(*C1, *D0))
                if pi != V:
                    yield pi


class Profile:
    """A potential obstruction with k free targets and the given cycle/path profile."""

    def edge(self, i, j):
        return 1 + i * self.n + j

    def add(self, *clause):
        self.clauses.append(tuple(clause))

    def fresh(self):
        self.highest += 1
        return self.highest

    def __init__(self, m, k, prof):
        self.n = m
        self.highest = m * m
        self.clauses = []
        A = tuple(range(m))
        r = m - k
        self.R = self.C = self.V = A
        e = self.edge
        add = self.add
        for i in A:
            add(e(i, i))
        b = {frozenset(B): self.fresh() for B in combinations(A, r)}
        C, D = nodes(*prof)
        H = frozenset(p[0] for p in D)
        Z = frozenset(chain(*C))
        B0 = frozenset(A) - frozenset(p[-1] for p in D)
        M = {i: j for p in [x + x[:1] for x in C] + D for i, j in zip(p, p[1:])}
        assert set(M) == B0 and set(M.values()) == set(A) - H
        add(b[B0])
        for i, j in M.items():
            add(e(i, j))
        for i in Z:
            for j in H:
                add(-e(i, j))
            for p in D:
                T = b[B0 - {i} | {p[-1]}]
                add(-T, -e(p[-1], M[i]))
                for h in H - {p[0]}:
                    add(-T, -e(p[-1], h))
        # Break symmetry by the row-major lexicographic maximum.
        for pi in symmetries(*prof):
            prefix = []
            for u, v in product(A, repeat=2):
                x, y = e(u, v), e(pi[u], pi[v])
                if x == y or u == v or M.get(u) == v or (u in Z and v in H):
                    continue
                add(*prefix, x, -y)
                t = self.fresh()
                add(*prefix, -x, -y, t)
                add(*prefix, x, y, t)
                prefix = [-t]
        # Every row occurs, and the basis exchange axiom holds.
        for i in A:
            add(*(b[B] for B in b if i in B))
        for U in b:
            for V in b:
                if len(U - V) <= 1:
                    continue
                for i in sorted(U - V):
                    add(-b[U], -b[V], *(b[(U - {i}) | {j}] for j in sorted(V - U)))
        # Double neighbourhood inequalities on a common basis.
        for w in range(r):
            for W in combinations(A, w):
                X = [v for v in A if v not in W]
                go = {}
                need = r - w
                for i in A:
                    g = go[i] = self.fresh()
                    if i in X:
                        add(-g, *(e(i, j) for j in X if j != i))
                    else:
                        for z in X:
                            add(-g, *(e(i, j) for j in X if j != z))
                for T in combinations(A, m - need + 1):
                    add(*(go[i] for i in T))
                if need == 1:
                    continue
                choices = []
                for T in combinations(A, need):
                    z = self.fresh()
                    choices.append(z)
                    for i in T:
                        add(-z, go[i])
                    add(-z, *(b[B] for B in b if B.issuperset(T)))
                add(*choices)

        # Path existence forces a flag, even though its converse is unnecessary.
        @lru_cache(None)
        def path(T, i):
            g = self.fresh()
            if not T:
                add(g)
            for j in sorted(T):
                add(-path(T - {j}, j), -e(j, i), g)
            return g

        for B, t in b.items():
            ends = tuple(sorted(set(A) - B))
            for group in product(range(k), repeat=len(B)):
                S = [set() for _ in range(k)]
                for v, a in zip(sorted(B), group):
                    S[a].add(v)
                add(-t, *(-path(frozenset(T), i) for i, T in zip(ends, S) if T))


# SHA-256 of the exact DIMACS files, including headers and line breaks.
DIGESTS = {
    "insert8": "66c1dbcccc01448fce97eb40c10792091acf1189e351ee8c8e07689a3c2b6eff",
    "full9": "ecad802e76faaaedd59541970ed682cf7674332ae73163725ff6a2ed0f400e6c",
    "insert9": "72142362268699e45dfa35d9481341eb93d43569645c4c6fe9fe79b689383c53",
    "split1": "c79a14039956cc2493a466c58666bce65abf06522ef120d10b1a560f8a35da08",
    "split2": "b72a2168c13879690cb7e050d638cb3d4553b64d35a6414895b0d8cc706dfc92",
    "split3": "e6457f2293404d6f291ca43cbda0caaf03b983d9e4fcfab69ab8f7122b721ee6",
    "split4": "17d6447244b26e612482ce599d6b45ab7724bdcd8736c7cc7bf31747d46dad3f",
    "split5": "45d5af1776d441677f5513ac38f54c6011dfb0e79685eb4d8b409297826b6938",
    "split6": "6a09ba5cdbd3d42fa315b6fddbc96b5be4211769616593a9666b7f13d172bc49",
    "split7": "c7533a22f65a3ae2bbbed473167e48170edcbf339556533b97a9ff6c76badb3a",
    "cycle-8-3-0": "06da7e2e760ba6b21de81b63fc3d441a573015f8181fcd192c469542a1a2e75b",
    "cycle-8-3-1": "1570b8c466988065c867f5d383158e033ee8db2448b52fc1f1bc9f4dbbc6175a",
    "cycle-8-3-2": "7b5ea431aa1abcf764c04a754b689ee016153d47e6d4ae1082ef2c8bbf1a3245",
    "cycle-8-3-3": "5976b3cfc6163cb6dccfce17b115468b15172a4ebe30d813465197553b2a7cd6",
    "cycle-8-3-4": "5c9358f2d9f6754382872d78947165bfba2ee7df96e881cd216a39fc770f1a28",
    "cycle-8-3-5": "d21841205daba90bb62a1721d4b704c78eb7731e8f69fcf795e4a99009b41e85",
    "cycle-8-3-6": "1cb507fac91d3eebe80fce77ce6cb40bcf5c67c59d43108ed12a8b48c7627798",
    "cycle-8-3-7": "c8e6f5d1d5aa5e8fa8ea08b6be459c4c1ac320d78dfae1bab6926f620353debd",
    "cycle-8-3-8": "70cdb1f5e51b9c7975b546508ddc716ae2ad9b8c988c66b720d2add68bbf0446",
    "cycle-8-4-0": "8d1be391b52468a22a6df982987ff89f21051c1f5692635aeadf3938965c2bf1",
    "cycle-8-4-1": "b346aa4490e4becf2b799f7efe62ff51face0071e8737d913029123316432d22",
    "cycle-8-4-2": "edf0aa1f224ce91a4db5ba6fc400e87dd453a73be1b1ec96999747309015bca7",
    "cycle-8-4-3": "2940b7c2ef33b5806f6b63b241fd039d815c3a336390f7efcf2a8790e0746c2d",
    "cycle-8-4-4": "6e6b7692f47c298e8c571f5c5a9c5d63d05353bfa7e99ae5ac9e47114d923a80",
    "cycle-8-5-0": "122f6804ae6641428b3691f987074088c1f45df9ac88a3c4cbf65715f5e8cf86",
    "cycle-8-5-1": "f17296b78d6592324cff6b740c72f432bdcf9efc7d2743bfa4cbcc105f444b6a",
    "cycle-8-6-0": "89768f514d71c39ec182d97b33859b1a6867bfaffff481fcd44ae7a01b44980d",
}


def systems():
    yield "insert8", insertion(8)
    yield "full9", insertion(9, canon=True, full=True, strict=True)
    yield "insert9", extended(9)
    for m in range(1, 8):
        yield f"split{m}", split(m)
    for k in range(3, 7):
        patterns = list(profiles(8, k))
        assert len(patterns) == {3: 9, 4: 5, 5: 2, 6: 1}[k]
        for j, pattern in enumerate(patterns):
            problem = Profile(8, k, pattern)
            yield f"cycle-8-{k}-{j}", (problem.highest, problem.clauses)


def verify(name, instance, directory, args):
    n, clauses = instance
    cnf = directory / (name + ".cnf")
    proof = directory / (name + ".drat")
    if cnf.exists() or proof.exists():
        raise FileExistsError("Choose an empty directory for --output")
    with cnf.open("w", encoding="ascii", newline="\n") as f:
        print("p cnf", n, len(clauses), file=f)
        for clause in clauses:
            assert all(1 <= abs(lit) <= n for lit in clause)
            print(*clause, 0, file=f)
    digest = hashlib.sha256(cnf.read_bytes()).hexdigest()
    if digest != DIGESTS[name]:
        raise ValueError(f"{name} has unexpected DIMACS hash {digest}")
    print(name, n, len(clauses), digest, end=" ", flush=True)
    if not args.prove:
        print("DIGEST OK", flush=True)
        return
    sat = subprocess.run(
        [args.cadical, str(cnf), str(proof)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if sat.returncode != 20 or b"s UNSATISFIABLE" not in sat.stdout.splitlines():
        raise RuntimeError(f"{name} was not certified UNSAT. {sat.stdout[-800:]!r}")
    result = subprocess.run(
        [args.checker, str(cnf), str(proof)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode != 0 or b"s VERIFIED" not in result.stdout.splitlines():
        raise RuntimeError(f"{name} failed DRAT verification. {result.stdout[-800:]!r}")
    print("UNSATISFIABLE VERIFIED", proof.stat().st_size, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--prove", action="store_true", help="run the solver and proof checker"
    )
    parser.add_argument(
        "--cadical", default="cadical", help="path to the CaDiCaL executable"
    )
    parser.add_argument(
        "--checker", default="drat-trim", help="path to the DRAT-trim executable"
    )
    parser.add_argument(
        "--output",
        type=Path,
        help="keep CNFs and, with --prove, DRAT files in a fresh directory",
    )
    parser.add_argument(
        "--only", nargs="+", choices=list(DIGESTS), help="select a subset by name"
    )
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O so assertions are enabled.")
    rotations()
    wanted = set(args.only or DIGESTS)
    seen = set()
    if args.output:
        args.output.mkdir(exist_ok=True, parents=True)
    for name, instance in systems():
        if name not in wanted:
            continue
        assert name not in seen
        with TemporaryDirectory() as tmp:
            verify(name, instance, args.output or Path(tmp), args)
        seen.add(name)
    if seen != wanted:
        raise RuntimeError("The case list is incomplete.")
    if args.prove:
        print(f"{len(seen)} proofs verified.")
    else:
        print(f"{len(seen)} formula digests match. No SAT proofs were checked.")


if __name__ == "__main__":
    main()
