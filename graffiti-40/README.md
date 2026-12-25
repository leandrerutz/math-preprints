# Graffiti.pc Conjecture 40

[Paper](Rutz-Graffiti-40.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25596257) · [Original instructions and counts](README.txt) · [All papers](../)

How small can a path cover be if a graph contains a large induced bipartite subgraph? Conjecture 40 asks whether $2f \ge b+p+1$, where $f$ and $b$ are the largest orders of an induced forest and an induced bipartite subgraph, and $p$ is the minimum number of paths in a vertex-disjoint path cover. The paper gives a relaxation that allows cycles and proves the original inequality for several classes of graphs.

## Reproduce the finite enumerations

Use a C++17 compiler, Python 3.10 or later and [nauty's genbg](https://pallini.di.uniroma1.it/). In a POSIX shell, run the commands below from this folder with the path to your own `genbg` executable.

```sh
g++ -O3 -std=c++17 verify-balanced-cores.cpp -o cores
g++ -O3 -std=c++17 verify-attachments.cpp -o attachments
python3 verify-balanced-cores.py /path/to/genbg ./cores
./attachments
```

| Check | Expected result |
| --- | --- |
| Lemma 4.3, parts of size six | 194,203 connected graphs |
| Lemma 4.3, parts of size seven | 1,566,381 matrices generated and 54,106 candidates tested |
| Lemma 4.4 | Five rows of counts as listed in [README.txt](README.txt), ending with `All bases certified.` |

The deposited programs independently implement the finite steps of Lemmas 4.3 and 4.4. The paper contains the reductions that justify those steps.
