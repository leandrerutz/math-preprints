# Bermond's conjecture on Hamilton decompositions of Cartesian products

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · [Preprint, version 1](https://doi.org/10.5281/zenodo.25690318) · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Formalization record](formalization.yaml)

A Hamilton cycle visits every vertex of a graph exactly once before returning to its start. Suppose the edges of two finite simple undirected graphs can be partitioned into *r* and *s* Hamilton cycles, respectively, with *r*, *s* ≥ 1. **Their Cartesian product admits a partition into *r* + *s* Hamilton cycles.** This is Theorem 1.1 of the preprint and the finite simple undirected graph case of [Bermond's Conjecture 1.11](https://hal.science/hal-02321683/document#page=3).

## Reading the statement

The single declaration selected in [comparator.json](comparator.json) is `Bermond.hamiltonDecomposition_boxProd`. Its statement uses the following conventions.

- A graph has type `SimpleGraph V` for a vertex type `V` with a `Fintype` instance. Every finite graph admits a labeling of this kind. Both vertex types lie in Lean’s `Type`. Adjacency is symmetric and irreflexive.
- `Bermond.HamiltonDecomposition G r` supplies an indexed family of closed walks in `G`. For each index in `Fin r`, mathlib's [cycle predicate](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/SimpleGraph/Paths.lean#L57-L80) prevents repeat edges and repeat vertices apart from the closing vertex. The support condition makes the cycle spanning. Each unordered edge belongs to exactly one index, giving both disjointness and coverage.
- In [mathlib's box product](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Combinatorics/SimpleGraph/Prod.lean#L42-L56), an edge changes precisely one coordinate along a factor edge. The conclusion applies the same decomposition predicate to this graph with rank `r + s`.
- Positive ranks exclude empty families. Graphs with fewer than three vertices cannot supply a cycle under this definition. The theorem needs no parity restriction, rank threshold or extra vertex-count hypothesis. It makes no claim about directed graphs, multiple edges or zero ranks.

The [Challenge](Challenge.lean) defines the decomposition predicate in full. Its sole deliberate `sorry` marks the target theorem for Comparator. The separate [Solution](Solution.lean) supplies the proof. Only propositional extensionality, quotient soundness and classical choice are permitted. No bound from the literature, table of search results or graph computation is an extra premise.

## Relation to previous work

[Richard Stong's Theorem 14](https://doi.org/10.1016/0012-365X(91)90354-5) gives sufficient conditions. For ranks *r* ≤ *s*, these include *s* ≤ 3*r*, *r* ≥ 3, even order of the first factor, or order at least 6⌈*s* / *r*⌉ − 3 of the second factor. The present argument uses Stong's reduction to one cycle factor. Its selection step adapts a matching-complex argument of [Aharoni, Berger, Kotlar and Ziv](https://doi.org/10.1002/jgt.22140).

[Dave Goel's Theorem 1.1](https://doi.org/10.5281/zenodo.25521350) applies when the larger rank is sufficiently high. His [formal statement](https://github.com/david44hello/paper_bermond-1978-conjecture-cartesian-products/blob/v4/lean/Bermond/Paper/Statements.lean#L59-L69) also lists three literature hypotheses. The present theorem covers every positive pair of ranks without those hypotheses. For example, taking an odd cycle and a graph of order 9 through 20 decomposed into four Hamilton cycles gives five Hamilton cycles in the product. This is the family in Goel's [Open Problem 7.2](https://mathpreprints.org/QWVAB.EUYZT/v4.pdf#page=34).

The [original Lean 4.8.0 development](https://github.com/leandrerutz/math-preprints/tree/6e68026711a3b8566c1f08efe8733c7fc4fd8c3e/bermond/lean) includes a separate formulation using cyclic lists and a rank-four corollary. This package ports the main graph theorem only. Its scope matches the preprint's Theorem 1.1. Independent peer review and priority remain unconfirmed.

## Checking the package

Use Lean and mathlib v4.37.1. The committed manifest fixes the dependency revisions. On a system with Git and elan, run these commands from the package root.

```sh
lake exe cache get
lake build Challenge Solution
```

The Challenge is expected to warn about its intentional placeholder. For a separate local comparison on a supported Linux system with bubblewrap available, run `lake comparator` on a clean checkout. Palomar’s [mechanical preflight](https://github.com/PalomarRegistry/PalomarSubmission#readme) checks the selected commit in a separate environment. Neither local compilation nor preflight constitutes a registry entry. The [submission process](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) also includes a separate automated review and an explicit registration decision.

## Contributions and license

Leandre Rutz directed the research, proposed the initial approach and tests, and reviewed the manuscript. OpenAI Codex developed the mathematical argument, wrote the formalization and verification programs, drafted and revised the paper, and prepared this port. The manuscript credits the system as OpenAI GPT 6.3 Astra. The author thanks Mika Han.

The [MIT license](LICENSE) covers this source snapshot. The [Zenodo paper](https://zenodo.org/records/25690318) carries CC BY 4.0. Dependencies and cited works retain their respective licenses.
