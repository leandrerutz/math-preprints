# Bermond's conjecture on Hamilton decompositions of Cartesian products

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Preprint · 27 December 2026

Bermond’s 1978 conjecture asks whether Hamilton decompositions are preserved under Cartesian products. For finite simple undirected graphs whose edges partition into $r$ and $s$ Hamilton cycles, with both ranks positive, the paper gives a construction of $r+s$ Hamilton cycles partitioning the product. The theorem has been checked in Lean 4.

[Zenodo DOI 10.5281/zenodo.25690318](https://doi.org/10.5281/zenodo.25690318) · [Hexagon 2612.09444v1](https://hexagonmath.org/2612.09444v1)

[Read the paper](paper/Bermond.pdf) · [LaTeX source](paper/Bermond.tex) · [Lean project](lean/) · [Download Lean files](Bermond-Lean.zip) · [Examples and tests](examples/)

A Hamilton cycle visits each vertex once before returning to its start. A Hamilton decomposition uses every edge exactly once across such cycles. [Bermond’s original question](https://hal.science/hal-02321683/document#page=3) concerns the product in which each edge changes exactly one coordinate.

Theorem 1.1 gives an affirmative answer for finite simple undirected graphs. If the two partitions have $r$ and $s$ Hamilton cycles, with $r,s\ge 1$, the product has a partition into $r+s$ Hamilton cycles. The argument includes the cases in [Goel’s Open Problem 7.2](https://mathpreprints.org/QWVAB.EUYZT/v4.pdf#page=34).

## Reading the construction

The reduction in Section 1 leaves a cycle as the first factor. Sections 3–6 open cycles into spanning paths and keep a matching of unused edges. The matching can pair endpoints differently from the paths. This freedom gives a tree of exchanges on three layers. Section 7 treats four layers. Pairs of layers can then be inserted to reach every length. Section 8 works through the product of a triangle and the complete graph on nine vertices.

## Checking the result

- **Formal proof.** [The main theorem](lean/Bermond.lean#L7272) is `Bermond.hamiltonDecomposition_boxProd`. [The project guide](lean/README.md) gives the build and replay commands for Lean 4.8.0, mathlib and Lean4Lean. [Orders.lean](lean/Orders.lean) checks an equivalent formulation. [SmallRank.lean](lean/SmallRank.lean) spells out the rank-four corollary.
- **Examples.** The [Python programs](examples/README.md) construct and independently check finite examples. From the `examples` directory, run `python3 article.py ../paper/Bermond.tex printed.json` and then `python3 verify.py printed.json`. These programs are separate from the formal proof.
- **Typesetting.** Run `pdflatex -no-shell-escape -halt-on-error Bermond.tex` in the `paper` directory three times. The source includes the figures and bibliography.
- **Integrity.** Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` from this directory.

## Research and review

The manuscript is a preprint and has not undergone independent peer review. Leandre Rutz directed the research, specified the initial approach and tests, and reviewed the manuscript. OpenAI Codex developed the proof, wrote the formalization and verification programs, and drafted and revised the text. The manuscript credits the AI tool as OpenAI GPT 6.3 Astra.

[All preprints](../)

