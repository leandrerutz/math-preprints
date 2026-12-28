# Graffiti.pc Conjecture 40

[Paper](Rutz-Graffiti-40.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25596257) · [Original instructions and counts](README.txt) · [All papers](../)

Graffiti.pc Conjecture 40 asks whether a connected graph on at least two vertices has a vertex-disjoint path cover with at most $2f-b-1$ paths. Here $f$ and $b$ are the largest orders of an induced forest and an induced bipartite subgraph.

Allowing cycles in the cover gives a sharp bound of $2f-b-2$ path components for graphs of order at least three. The paper proves the original inequality in several cases, including four-regular graphs and five-regular bipartite graphs. The general conjecture remains open in this work.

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

## Authorship and AI assistance

Leandre Rutz directed the research throughout. He used ChatGPT to develop the arguments, check the finite cases and draft the paper. He used OpenAI Codex to revise the exposition and to write and run independent implementations of the algorithms in Lemmas 4.3 and 4.4. These implementations replace the original verification programs in the deposit.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.
