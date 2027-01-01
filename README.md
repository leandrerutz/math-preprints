# Mathematics preprints

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Research preprints and verification files

Each title opens the cited version on Zenodo. The PDF links open the manuscripts on GitHub.

## Graffiti.pc Conjecture 40

[**Induced forests, simple 2-matchings, and path covers in Graffiti.pc Conjecture 40**](https://doi.org/10.5281/zenodo.25843218) · Version 2 · 31 December 2026

Write $f$ and $b$ for the largest orders of an induced forest and an induced bipartite subgraph. Version 2 proves the path cover inequality whenever $b-f\le9$ or the independence number is at most twelve. It also gives three structural conditions on a maximum induced bipartite subgraph. The general case remains open.

[PDF](graffiti-40/Rutz-Graffiti-40.pdf) · [Version 1](https://doi.org/10.5281/zenodo.25596257)

[LaTeX](graffiti-40/Rutz-Graffiti-40.tex) · [Proofs and reproduction instructions](graffiti-40/) · [Verification program](graffiti-40/verify-v2.py) · [Run log](graffiti-40/verification-v2.txt)

## Vertex reconstruction and distinct walk sequences

[**The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences**](https://doi.org/10.5281/zenodo.25721868) · 28 December 2026

The paper proposes a proof of the Kelly–Ulam reconstruction conjecture for graphs whose vertices have distinct walk sequences. It uses weighted subgraph counts from the vertex deck and requires no rank bound on the walk matrix. The unrestricted conjecture remains open.

[PDF](kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.pdf)

[LaTeX](kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) · [Proof outline and verification](kelly-ulam/) · [Python and Lean checks](kelly-ulam/verification/)

## Hamilton decompositions of Cartesian products

[**Bermond’s conjecture (1978) on Hamilton decompositions of Cartesian products**](https://doi.org/10.5281/zenodo.25690318) · 27 December 2026

This preprint presents a complete proof of Jean-Claude Bermond’s 1978 conjecture on Hamilton decompositions of Cartesian products. For finite simple undirected graphs with Hamilton decompositions of positive ranks $r$ and $s$, the Cartesian product has a Hamilton decomposition of rank $r+s$. The theorem is formalized in Lean 4.

[PDF](bermond/paper/Bermond.pdf) · [Hexagon 2612.09444](https://hexagonmath.org/2612.09444)

[LaTeX](bermond/paper/Bermond.tex) · [Lean proof](bermond/lean/) · [Examples and verification](bermond/)

## Vertex deletion and the Wiener index

Deleting a vertex removes every pair containing it. It can also force longer paths between the vertices that remain. Can those detours increase the sum of all pairwise distances, no matter which vertex is removed?

The first paper constructs infinitely many cubic graphs with the same positive increase at every vertex. The second constructs bipartite examples of arbitrarily large minimum degree. They answer Questions 13 and 14 in Stijn Cambie’s [*Towards the essence of Šoltés’ problem*](https://arxiv.org/abs/2406.03451).

| Question | Preprint | Files |
| --- | --- | --- |
| 13 · Equal increase at every vertex | [Infinitely many negative-Šoltés graphs](https://doi.org/10.5281/zenodo.25615530) | [LaTeX](soltes/Question13.tex) · [PDF](soltes/Question13.pdf) |
| 14 · Unbounded minimum degree | [Unbounded minimum degree under strict increase of the Wiener index](https://doi.org/10.5281/zenodo.25615572) | [LaTeX](soltes/Question14.tex) · [PDF](soltes/Question14.pdf) |

[Compare the constructions, see related work and run the finite checks](soltes/)

## Other preprints

| Paper | Main result | Resources |
| --- | --- | --- |
| [Average distance in Eulerian graphs with independence number two](https://doi.org/10.5281/zenodo.25596106) | A ten-vertex claw-free Eulerian graph has average distance 5/3, exceeding the proposed bound of 3/2. The paper determines the maximum Wiener index at independence number two. | [Census](eulerian-graphs/) · [PDF](eulerian-graphs/Rutz-Eulerian-Average-Distance.pdf) |
| [A base-21 counterexample to the inequality condition for regular Kaprekar cycles](https://doi.org/10.5281/zenodo.25596293) | A 45-digit cycle of period three violates the proposed condition. An extension gives examples at every odd width from 45 onward. | [Certificate](kaprekar/) · [PDF](kaprekar/Kaprekar-Counterexample.pdf) |

## Citation and reproducibility

[BibTeX entries](references.bib) identify each paper. Use the individual DOI where available. The [checksum list](SHA256SUMS) covers the papers and supporting files. To check them from the repository root on Linux, run `sha256sum -c SHA256SUMS`.

Each folder explains what its programs test and how to run them. The Python programs check finite examples and enumerations and generate Boolean formulae for the Graffiti paper. The Bermond folder also contains a formal proof of the general theorem.

The Zenodo deposits carry the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).

## Authorship and AI assistance

Leandre Rutz directed the research for each preprint. He used OpenAI tools, including ChatGPT and Codex, to explore mathematical ideas, develop and check proofs, write verification programs and revise the exposition. The project READMEs and Zenodo records describe how he used these tools for each paper.

For the earlier releases, the author reports independently verifying the mathematical arguments and taking full responsibility for their accuracy and content. The new results in Version 2 of the Graffiti.pc paper await independent mathematical review. Its computational checks cover the finite claims specified in the paper.
