"""Reproduce Table 1 and the three graph6 witnesses in Leandre Rutz,
Average distance in Eulerian graphs with independence number two.

Independent implementation prepared with OpenAI Codex for the preprint.
Run with Python 3.10+ and no additional packages:
  python verify.py
or, for offline use, place eul3c.g6 through eul10c.g6 in a directory:
  python verify.py DIRECTORY
Data: B. D. McKay, Combinatorial Data, connected Eulerian graphs,
https://users.cecs.anu.edu.au/~bdm/data/graphs.html (CC BY 4.0).
"""
from itertools import combinations
from pathlib import Path
import sys
from urllib.request import urlopen

BASE = "https://users.cecs.anu.edu.au/~bdm/data/"
EXPECTED = {3:(1,1,0,None), 4:(1,1,0,8), 5:(4,3,0,15), 6:(8,5,0,21),
            7:(37,12,0,30), 8:(184,27,0,42), 9:(1782,80,0,53),
            10:(31026,220,3,75)}
WITNESSES = {"IQhVUjjto":(2,68), "IQhTUjTiw":(2,75), "ICOcePkqO":(3,103)}

def census(n):
    name = f"eul{n}c.g6"
    if len(sys.argv) == 2:
        data = (Path(sys.argv[1]) / name).read_bytes()
    else:
        with urlopen(BASE + name, timeout=60) as response:
            data = response.read()
    return data.decode("ascii").removeprefix(">>graph6<<").splitlines()

def decode(code, n):
    if len(code) != 1+(n*(n-1)+11)//12 or ord(code[0])-63 != n:
        raise ValueError(f"Bad graph6 order or length in {code}")
    adj = [set() for _ in range(n)]
    bits = (b for c in code[1:] for b in f"{ord(c)-63:06b}")
    for j in range(n):
        for i in range(j):
            if next(bits) == "1":
                adj[i].add(j)
                adj[j].add(i)
    if any(len(s)%2 for s in adj):
        raise ValueError(f"Odd degree in {code}")
    return adj

def independent_number(adj, vertices):
    if not vertices:
        return 0
    v = min(vertices)
    rest = vertices - {v}
    return max(independent_number(adj, rest),
               1 + independent_number(adj, rest-adj[v]))

def wiener(adj):
    total = 0
    for start in range(len(adj)):
        frontier = seen = {start}
        d = 0
        while frontier:
            d += 1
            frontier = set.union(*(adj[v] for v in frontier)) - seen
            seen = seen | frontier
            total += d * len(frontier)
        if len(seen) != len(adj):
            raise ValueError("Disconnected census entry")
    return total // 2

def main():
    if len(sys.argv) > 2:
        sys.exit("Usage: python verify.py [DIRECTORY]")
    found = {}
    print("n  connected  claw-free  violations  max-W(alpha=2)")
    for n, expected in EXPECTED.items():
        codes = census(n)
        if len(codes) != len(set(codes)):
            sys.exit("Duplicate census entry")
        free = bad = 0
        best = None
        for code in codes:
            adj = decode(code, n)
            if any(y not in adj[x] and z not in adj[x] and z not in adj[y]
                   for neighbors in adj for x,y,z in combinations(neighbors, 3)):
                continue
            free += 1
            alpha = independent_number(adj, set(range(n)))
            w = wiener(adj)
            if alpha == 2 and (best is None or w > best):
                best = w
            if 2*w > (alpha+1)*(n*(n-1)//2):
                bad += 1
                found[code] = (alpha, w)
        result = len(codes), free, bad, best
        print(n, *result, sep="\t")
        if result != expected:
            sys.exit(f"Mismatch at order {n}, expected {expected}")
    print("graph6, (alpha, W):", found)
    if found != WITNESSES:
        sys.exit("Witness mismatch")
    print("All entries agree.")

if __name__ == "__main__":
    main()
