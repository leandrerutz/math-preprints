# Average distance in Eulerian graphs

[Download PDF](https://zenodo.org/records/25596106/files/Rutz-Eulerian-Average-Distance.pdf?download=1) · [Zenodo](https://doi.org/10.5281/zenodo.25596106) · [Python census](verify.py) · [All papers](../)

How large can the average distance be in a connected Eulerian graph with independence number two? The paper determines the maximum Wiener index at each order. The largest average distance tends to $2$ along even orders and to $3/2$ along odd orders.

Joining two disjoint copies of $K_5$ by the four edges of $K_{2,2}$ gives a claw-free graph with average distance $75/45=5/3$. It exceeds the proposed AutoGraphForge bound of $3/2$. A census shows that ten vertices are necessary.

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

## Authorship and AI assistance

Leandre Rutz directed the research throughout. He used 6.2 Astra to help develop the proofs, write code and draft the paper. He used OpenAI Codex to revise the exposition and to write and run a separate census check. The program reproduced Table 1 and all three graph6 witnesses. It checks the finite census only.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.
