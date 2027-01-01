"""Check the Petersen square and cube certificates on page 2 of the note.

Run python3 verify.py with the standard library only. The argument for higher
powers is in the paper.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re


def read_words(source):
    """Read the three single-line words and four ten-line words from the TeX."""
    _, certificates = source.split(r"\textsc{Square.")
    square, cube = certificates.split(r"\textsc{Cube.")
    for r, section, height in [(2, square, 1), (3, cube, 10)]:
        rows = [line.strip() for line in section.splitlines()
                if line.lstrip().startswith(r"\hbox")]
        if len(rows) != (3 * r // 2) * height:
            raise ValueError(f"Power {r}: wrong number of certificate rows")
        digits = []
        for number, row in enumerate(rows, 1):
            match = re.fullmatch(r"\\hbox\{([0-9 ]+)\}", row)
            row_digits = match[1].replace(" ", "") if match else ""
            if len(row_digits) != 100:
                raise ValueError(f"Power {r}: malformed row {number}")
            digits.append(row_digits)
        yield r, ["".join(digits[i:i + height]) for i in range(0, len(rows), height)]


def power_edges(r):
    """Build the target graph independently, using disjoint pairs from a 5-set."""
    # Labels 0,...,4 denote x_i and 5,...,9 denote y_i in the note.
    labels = [{2 * i % 5, (2 * i + 1) % 5} for i in range(5)]
    labels += [{(2 * i + 2) % 5, (2 * i + 4) % 5} for i in range(5)]
    base = [(a, b) for a, b in combinations(range(10), 2)
            if labels[a].isdisjoint(labels[b])]
    edges = set()
    for fixed in product(range(10), repeat=r - 1):
        for j in range(r):
            left, right = fixed[:j], fixed[j:]
            for a, b in base:
                edges.add((left + (a,) + right, left + (b,) + right))
    return edges


def step(vertex, digit):
    """Apply one move 3j+t in coordinate j, starting the coordinates at zero."""
    j, t = divmod(int(digit), 3)
    if j >= len(vertex):
        raise ValueError(f"Power {len(vertex)}: invalid digit {digit}")
    side, i = divmod(vertex[j], 5)
    if t == 2:
        value = 5 * (1 - side) + i
    else:
        delta = 1 if side == 0 else 2
        value = 5 * side + (i + (delta if t == 0 else -delta)) % 5
    return vertex[:j] + (value,) + vertex[j + 1:]


def verify(r, words):
    vertices = set(product(range(10), repeat=r))
    remaining = power_edges(r)
    if len(remaining) != 3 * r * len(vertices) // 2 or len(words) != 3 * r // 2:
        raise ValueError(f"Power {r}: unexpected edge or cycle count")
    for number, word in enumerate(words, 1):
        name = f"Power {r}, cycle {number}"
        start = current = (0,) * r
        seen = set()
        for k, digit in enumerate(word, 1):
            if current in seen:
                raise ValueError(f"{name}, step {k}: repeated vertex")
            seen.add(current)
            target = step(current, digit)
            edge = (min(current, target), max(current, target))
            if edge not in remaining:
                raise ValueError(f"{name}, step {k}: repeated or invalid edge")
            remaining.remove(edge)
            current = target
        if current != start or seen != vertices:
            raise ValueError(f"{name}: not a closed Hamilton cycle")

    # The square must be exhausted. In the cube each vertex must occur once.
    degrees = Counter(v for edge in remaining for v in edge)
    if any(degrees[v] != r % 2 for v in vertices):
        raise ValueError(f"Power {r}: incorrect residual degrees")
    print(f"Power {r}: {len(words)} Hamilton cycles, {len(words) * len(vertices)} "
          f"cycle edges, {len(remaining)} matching edges.")


if __name__ == "__main__":
    path = Path(__file__).resolve().parent / "paper" / "Petersen-powers.tex"
    for dimension, cycles in read_words(path.read_text(encoding="utf-8")):
        verify(dimension, cycles)
