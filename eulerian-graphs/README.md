# Average distance in Eulerian graphs

[Paper](Rutz-Eulerian-Average-Distance.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25596106) · [Python census](verify.py) · [All papers](../)

Take two disjoint five-vertex cliques and join two chosen vertices on each side by all four possible cross edges. Of the 45 unordered pairs, 24 are at distance one, 12 at distance two and nine at distance three. The average is $75/45 = 5/3$, exceeding the proposed bound of $3/2$.

## Reproduce Table 1

From this folder, run the deposited script with Python 3.10 or later. It uses only the standard library and downloads the connected Eulerian graph lists from [Brendan McKay's Combinatorial Data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html).

```sh
python verify.py
```

To work offline, put `eul3c.g6` through `eul10c.g6` in a directory and supply its path as the only argument.

```sh
python verify.py /path/to/census
```

At order ten, the script checks 31,026 connected Eulerian graphs, finds 220 claw-free graphs and reports three violations. It also verifies the three graph6 witnesses. The proof for general orders is in the paper.
