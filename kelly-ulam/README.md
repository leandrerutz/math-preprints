# The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Preprint · 28 December 2026

[Zenodo DOI 10.5281/zenodo.25721868](https://doi.org/10.5281/zenodo.25721868)

[Download PDF](https://zenodo.org/records/25721868/files/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.pdf?download=1) · [LaTeX source](paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex) · [Verification guide](verification/README.md) · [Download the checks](The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences-verification.zip)

The Kelly–Ulam reconstruction conjecture asks whether a finite simple graph on at least three vertices is determined, up to isomorphism, by the multiset of its unlabelled vertex-deleted subgraphs. This multiset is the vertex deck.

The paper proposes a proof when the rows of the walk matrix are pairwise distinct. For each pair of vertices there must be a length for which different numbers of walks start at the two vertices. The proof uses weighted subgraph counts recovered from the deck and imposes no rank condition on the walk matrix. The unrestricted conjecture remains open.

## Reading the paper

- **Sections 1–2** compare earlier results and explain how to recover weighted subgraph counts from the deck. Example 1.2 separates the hypothesis from several earlier sufficient conditions.
- **Sections 3–7** constrain the possible differences between two reconstructions and reduce the problem to three possible orders.
- **Sections 8–10** treat the three orders using residues and successive walk counts.
- **Section 11** describes the scope and reproducible checks. The proof uses [McKay’s Theorem 3.1(a)](https://arxiv.org/pdf/2102.01942#page=4) for orders four through thirteen.

## Verification

Run the following from the `kelly-ulam` directory with Python 3.10 or later. Adding `--lean` checks eight integer deductions with Lean 4.14.0. The Python examples and Lean deductions cover parts of the argument. The full theorem has not been formalized.

```sh
python3 -B verification/run_checks.py
python3 -B verification/run_checks.py --lean
```

The LaTeX source includes the bibliography. Compile it with `tectonic paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex`. The [checksums](SHA256SUMS) cover the paper, source and verification files.

## Authorship and AI assistance

Leandre Rutz directed the research throughout, focusing on walk counts across vertex-deleted subgraphs. He used OpenAI Codex (GPT-6.3 Astra) to propose key ideas, develop and check the mathematical arguments, identify related work and write and run the verification programs. Codex also drafted the manuscript and helped refine its structure and wording.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.
