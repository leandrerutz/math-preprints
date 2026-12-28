# Mathematics preprints

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Research preprints and verification files

## Vertex reconstruction and distinct walk sequences

[**The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences**](kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.pdf) · 28 December 2026

The paper proposes a proof of vertex reconstruction for graphs in which every vertex has a distinct sequence of walk counts. It imposes no rank condition on the walk matrix. The unrestricted conjecture remains open.

[Zenodo DOI 10.5281/zenodo.25721868](https://doi.org/10.5281/zenodo.25721868)

[LaTeX](kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) · [Proof outline and verification](kelly-ulam/) · [Python and Lean checks](kelly-ulam/verification/)

## Hamilton decompositions of Cartesian products

[**Bermond’s conjecture on Hamilton decompositions of Cartesian products**](bermond/paper/Bermond.pdf) · 27 December 2026

If the edges of two finite simple graphs split into Hamilton cycles, can the edges of their Cartesian product be split the same way? Leandre Rutz presents a complete, AI-assisted proof of Jean-Claude Bermond’s 1978 conjecture, formalized and checked in Lean 4.

[Zenodo DOI 10.5281/zenodo.25690318](https://doi.org/10.5281/zenodo.25690318) · [Hexagon 2612.09444v1](https://hexagonmath.org/2612.09444v1)

[LaTeX](bermond/paper/Bermond.tex) · [Lean proof](bermond/lean/) · [Examples and verification](bermond/)

## Vertex deletion and the Wiener index

Deleting a vertex removes every pair containing it. It can also force longer paths between the vertices that remain. Can those detours increase the sum of all pairwise distances, no matter which vertex is removed?

These two papers address Questions 13 and 14 in Stijn Cambie's [*Towards the essence of Šoltés’ problem*](https://arxiv.org/abs/2406.03451).

| Question | Preprint | Files |
| --- | --- | --- |
| 13 · Equal increase at every vertex | [Infinitely many negative-Šoltés graphs](soltes/Question13.pdf) | [LaTeX](soltes/Question13.tex) · [DOI](https://doi.org/10.5281/zenodo.25615530) |
| 14 · Unbounded minimum degree | [Unbounded minimum degree under strict increase of the Wiener index](soltes/Question14.pdf) | [LaTeX](soltes/Question14.tex) · [DOI](https://doi.org/10.5281/zenodo.25615572) |

[Compare the constructions, see related work and run the finite checks](soltes/)

## Other preprints

| Paper | Main result | Resources |
| --- | --- | --- |
| [Average distance in Eulerian graphs with independence number two](eulerian-graphs/Rutz-Eulerian-Average-Distance.pdf) | Two copies of K₅ joined by four edges give a counterexample of minimum order. The paper also determines the maximum Wiener index at independence number two. | [Census](eulerian-graphs/) · [DOI](https://doi.org/10.5281/zenodo.25596106) |
| [Induced forests, simple 2-matchings, and path covers in Graffiti.pc Conjecture 40](graffiti-40/Rutz-Graffiti-40.pdf) | The paper proves the inequality for several graph classes, including five-regular bipartite graphs. The general case remains open in this work. | [Enumerations](graffiti-40/) · [DOI](https://doi.org/10.5281/zenodo.25596257) |
| [A base-21 counterexample to the inequality condition for regular Kaprekar cycles](kaprekar/Kaprekar-Counterexample.pdf) | A 45-digit cycle of period three violates the proposed condition. An extension gives examples at every odd width from 45 onward. | [Certificate](kaprekar/) · [DOI](https://doi.org/10.5281/zenodo.25596293) |

## Citation and reproducibility

[BibTeX entries](references.bib) identify each paper. Use the individual DOI where available. The [checksum list](SHA256SUMS) covers the papers and supporting files. To check them from the repository root on Linux, run `sha256sum -c SHA256SUMS`.

Each folder explains what its programs test and how to run them. The Python checks cover finite examples and enumerations. The Bermond folder also contains a formal proof of the general theorem.

The Zenodo deposits carry the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/). The linked records describe the use of ChatGPT or OpenAI Codex in the research, writing and verification of each paper.
