# Bermond's conjecture (1978) on Hamilton decompositions of Cartesian products

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Preprint · 27 December 2026

This preprint presents a complete proof of Jean-Claude Bermond’s 1978 conjecture on Hamilton decompositions of Cartesian products. If the edges of two finite simple undirected graphs can be partitioned into $r$ and $s$ Hamilton cycles, respectively, then the edges of their Cartesian product can be partitioned into $r+s$ Hamilton cycles. The proof covers all positive integers $r$ and $s$.

[Zenodo DOI 10.5281/zenodo.25690318](https://doi.org/10.5281/zenodo.25690318) · [Hexagon 2612.09444](https://hexagonmath.org/2612.09444)

[Download PDF](https://zenodo.org/records/25690318/files/Bermond.pdf?download=1) · [LaTeX source](paper/Bermond.tex) · [Lean project](lean/) · [Download Lean files](Bermond-Lean.zip) · [Examples and tests](examples/)

A Hamilton cycle visits each vertex once before returning to its start. A Hamilton decomposition uses every edge exactly once across such cycles. [Bermond’s original question](https://hal.science/hal-02321683/document#page=3) concerns the product in which each edge changes exactly one coordinate.

Theorem 1.1 includes the cases in [Goel’s Open Problem 7.2](https://mathpreprints.org/QWVAB.EUYZT/v4.pdf#page=34). The full theorem has been formalized in Lean 4 and checked by the Lean kernel and Lean4Lean.

## Reading the construction

The reduction in Section 1 leaves a cycle as the first factor. Sections 3–6 open cycles into spanning paths and keep a matching of unused edges. The matching can pair endpoints differently from the paths. This freedom gives a tree of exchanges on three layers. Section 7 treats four layers. Pairs of layers can then be inserted to reach every length. Section 8 works through the product of a triangle and the complete graph on nine vertices.

## Checking the result

- **Formal proof.** [The main theorem](lean/Bermond.lean#L7272) is `Bermond.hamiltonDecomposition_boxProd`. [The project guide](lean/README.md) gives the build and replay commands for Lean 4.8.0, mathlib and Lean4Lean. [Orders.lean](lean/Orders.lean) checks an equivalent formulation. [SmallRank.lean](lean/SmallRank.lean) spells out the rank-four corollary.
- **Examples.** The [Python programs](examples/README.md) construct and independently check finite examples. From the `examples` directory, run `python3 article.py ../paper/Bermond.tex printed.json` and then `python3 verify.py printed.json`. These programs are separate from the formal proof.
- **Typesetting.** Run `pdflatex -no-shell-escape -halt-on-error Bermond.tex` in the `paper` directory three times. The source includes the figures and bibliography.
- **Integrity.** Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` from this directory.

## Authorship and AI assistance

Leandre Rutz directed the research throughout, including the choice of approach and test cases. He used OpenAI Codex (GPT-6.3 Astra) to propose key ideas, develop the proof, check it for gaps and write the Lean 4 formalisation and verification programs. Codex also drafted the manuscript and helped refine its structure and wording.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.

[All preprints](../)
