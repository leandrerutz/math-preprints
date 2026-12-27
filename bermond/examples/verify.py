"""Independent certificate validator. Standard library only, no constructor imports.

Run: python3 verify.py certificate.json [another.json ...]
Each file may contain a single object or a list of objects.
"""
from collections import Counter
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def pairs(order, count):
    require(isinstance(order, list), "expected a list of vertices")
    require(len(order) == count and all(type(x) is int for x in order)
            and sorted(order) == list(range(count)), "not a vertex permutation")
    return [(min(x, y), max(x, y))
            for x, y in zip(order, order[1:] + order[:1])]


def factor(cycles):
    require(isinstance(cycles, list) and cycles and isinstance(cycles[0], list),
            "expected nonempty list of cycles")
    n = len(cycles[0])
    require(n >= 3, "order below three")
    counts = Counter(e for order in cycles for e in pairs(order, n))
    require(all(v == 1 for v in counts.values()), "repeated factor edge")
    return n, counts


def verify(cert):
    """Vertex (g,h) is numbered g*|H| + h. Closures are implicit."""
    require(isinstance(cert, dict) and {"G", "H", "product"} <= cert.keys(),
            "incomplete certificate")
    G, H, product = (cert[k] for k in ("G", "H", "product"))
    m, base_g = factor(G)
    n, base_h = factor(H)
    require(isinstance(product, list) and len(product) == len(G) + len(H),
            "incorrect number of output cycles")
    expected = Counter()
    for x, y in base_g:
        for i in range(n):
            expected[n*x+i, n*y+i] += 1
    for x, y in base_h:
        for j in range(m):
            expected[n*j+x, n*j+y] += 1
    actual = Counter(edge for order in product for edge in pairs(order, m*n))
    if actual != expected:
        missing = list((expected - actual).items())[:3]
        extra = list((actual - expected).items())[:3]
        raise ValueError(f"edge mismatch, examples {missing=} {extra=}")
    return m*n, len(expected)


if __name__ == "__main__":
    total = vertices = edges = 0
    for name in sys.argv[1:]:
        with open(name, encoding="utf-8") as file:
            data = json.load(file)
        for obj in data if isinstance(data, list) else [data]:
            nv, ne = verify(obj)
            vertices += nv
            edges += ne
            total += 1
    require(total, "supply certificate filename(s)")
    print(f"PASS {total} decompositions, {vertices} vertices, {edges} edges")
