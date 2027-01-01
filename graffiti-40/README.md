# Induced forests, simple 2-matchings, and path covers in Graffiti.pc Conjecture 40

Leandre Rutz · Version 2 · 31 December 2026

[Download PDF](https://zenodo.org/records/25843218/files/Rutz-Graffiti-40.pdf?download=1) · [LaTeX](Rutz-Graffiti-40.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25843218) · [Verification program](verify-v2.py) · [Run log](verification-v2.txt)

## What the paper proves

For a connected graph on at least two vertices, write $p$ for the least number of vertex-disjoint paths covering all vertices. Let $f$ and $b$ be the maximum orders of an induced forest and an induced bipartite subgraph, and let $\alpha$ be the independence number. Graffiti.pc Conjecture 40 asks whether $2f \ge b+p+1$.

Theorem 1.1 proves $p \le \alpha+f-b$ when $b-f\le9$ or $\alpha\le12$. In particular this covers $b\le23$ and every graph in which at most nine vertex deletions suffice to leave a forest. The theorem also gives the conjectured inequality when $b-f\le8+(f-\alpha)$ or $f-p\le7$. These bounds place no limit on the order of the graph.

Theorem 1.2 gives three structural conditions on a maximum induced bipartite subgraph. For example, it suffices that every vertex on one side has degree at most three in that subgraph. The method assigns distinct representatives to path ends while excluding directed cycles.

The sharp simple 2-matching bound and the results for four-regular graphs, five-regular bipartite graphs and bipartite graphs with opposite degree bounds five and four are retained. The unrestricted conjecture and the general bipartite case remain open in this work.

## Build the paper

The LaTeX source contains the bibliography and the TikZ figure. It needs no external files or shell escape. Use a TeX Live installation with the AMS classes, Latin Modern and TikZ.

~~~
pdflatex -no-shell-escape -halt-on-error Rutz-Graffiti-40.tex
pdflatex -no-shell-escape -halt-on-error Rutz-Graffiti-40.tex
pdflatex -no-shell-escape -halt-on-error Rutz-Graffiti-40.tex
~~~

## Reproduce the finite proofs

Run these commands from the directory containing the program. Python 3.10 or later suffices for the first command. All Python dependencies are in the standard library.

~~~
python3 verify-v2.py
~~~

This checks the 55 allowed transitions in Section 9 and regenerates all 27 Boolean formulae. It compares their DIMACS files with the recorded SHA-256 digests. Matching a digest verifies the input only. To establish unsatisfiability, run the second command below with a solver and a proof checker.

The reference run used [CaDiCaL 3.1.1](https://github.com/arminbiere/cadical/tree/601d873c26b9061c6f35a5a39d59a18ed175010e) and [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). The following POSIX commands build those revisions in a fresh directory with Git, Make, a C compiler and a C++ compiler available.

~~~
git clone https://github.com/arminbiere/cadical.git cadical
git -C cadical checkout 601d873c26b9061c6f35a5a39d59a18ed175010e
(cd cadical && ./configure -q && make -j2)
git clone https://github.com/marijnheule/drat-trim.git drat-trim
git -C drat-trim checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
cc -O2 drat-trim/drat-trim.c -o drat-trim/drat-trim
~~~

Use a fresh output directory to keep the inputs and proofs. The reference run generated about 440 MB of binary DRAT proofs. Omit the output option to use temporary storage for one case at a time.

~~~
python3 verify-v2.py --prove --cadical ./cadical/build/cadical \
  --checker ./drat-trim/drat-trim --output traces
~~~

| Cases | Number | Purpose |
| --- | ---: | --- |
| insert8, full9, insert9 | 3 | Insertion on a path and the one-free-target condition in Appendix A |
| split1 through split7 | 7 | Splitting a cycle to complete the proof for ten rows |
| cycle-8-* | 17 | Path and cycle length profiles with several free targets in Appendix B |

The expected final line is “27 proofs verified.” Each row of the [reference log](verification-v2.txt) reports the instance name, variable count, clause count, DIMACS SHA-256 digest, solver status, checker status and proof size in bytes. Proof sizes can vary with the build. The optional argument `--only split3` selects a single small example.

For a second check, convert a retained proof to LRAT with DRAT-trim and check it with the separate LRAT checker. This example uses the same small instance.

~~~
cc -O2 drat-trim/lrat-check.c -o drat-trim/lrat-check
./drat-trim/drat-trim traces/split3.cnf traces/split3.drat -L traces/split3.lrat
./drat-trim/lrat-check traces/split3.cnf traces/split3.lrat
~~~

The checkers establish unsatisfiability of the generated formulae. The graph-theoretic reductions and encodings require mathematical review.

## Earlier version

[Version 1 on Zenodo](https://doi.org/10.5281/zenodo.25596257) and the [original GitHub snapshot](https://github.com/leandrerutz/math-preprints/tree/161eb60e40b286d970ea103d53366b964718a48a/graffiti-40) preserve the earlier paper and its enumerations. In the GitHub folder, README.txt, verify-balanced-cores.cpp, verify-balanced-cores.py and verify-attachments.cpp belong to Version 1. The proof in Version 2 supersedes the finite steps of the former Lemmas 4.3 and 4.4.

## Authorship and license

Leandre Rutz directed the research. ChatGPT assisted with Version 1. OpenAI Codex assisted extensively with the new arguments, counterexample searches, verification programs and writing of Version 2. The new results await independent mathematical review.

The [Zenodo deposit](https://doi.org/10.5281/zenodo.25843218) is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
