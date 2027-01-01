# Hamilton decompositions of Cartesian products with the infinite square grid

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Version 1 · 1 January 2027

[Zenodo](https://doi.org/10.5281/zenodo.25871855) · [Download PDF](https://zenodo.org/records/25871855/files/Rutz-Infinite-Grid.pdf?download=1) · [LaTeX source](main.tex) · [Lean 4 project](Rutz-Infinite-Grid-Lean.zip) · [Verification log](Lean-verification.txt)

## The result

Let F be a nonempty finite simple graph decomposing into s Hamilton cycles. If G and H decompose into p and q spanning double rays, then F □ G □ H has exactly continuum many pairwise nonisomorphic decompositions into s + p + q spanning double rays. All three numbers of parts are positive and finite. Isomorphisms may permute the parts.

In particular, the product of a cycle of any length at least three with the infinite square grid admits three spanning double rays partitioning its edges. This answers the odd-cycle question raised by [Jack Neubecker](https://jneu.blog/2022/04/05/does-this-graph-have-a-hamilton-decomposition/).

The proof first separates the red edges on fresh levels. It closes the rows into finite cycles, merges them and opens the remaining cycle into a double ray. A construction using bounded walks distinguishes the isomorphism classes.

## Reading and checking the proof

Appendix B identifies the Lean declarations for the main results. Unzip the Lean project and begin with Grid/Main.lean for the two theorems or Grid.lean for the mathlib SimpleGraph versions. The archive contains the full project, the proof of the earlier finite product theorem used for the additional finite factors, and the pinned dependency manifest.

With elan, Git and Python 3 available, run the following in the extracted Rutz-Infinite-Grid-Lean directory.

```sh
lake exe cache get
lake env python3 verify.py
```

The check uses Lean 4.8.0 and mathlib v4.8.0. It recompiles 42 proof modules in an empty directory and inspects 26 axiom reports. The only reported dependencies are propositional extensionality, classical choice and quotient soundness. Mechanical checking concerns the formal statements. It does not establish priority or constitute peer review.

To typeset the paper, run `pdflatex -no-shell-escape main.tex` three times. Figures and bibliography are included in the source.

## Acknowledgements

Leandre Rutz directed the research, helped develop the proof and checked the arguments. He used OpenAI Codex to help develop the switching and counting arguments, draft and revise the paper, write finite tests and formalise the proof in Lean 4.

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [GitHub](https://github.com/leandrerutz/math-preprints/tree/main/infinite-grid)
