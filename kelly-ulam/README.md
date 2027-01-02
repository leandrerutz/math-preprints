# The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Preprint · Version 2 · 2 January 2027

[Zenodo DOI 10.5281/zenodo.25904337](https://doi.org/10.5281/zenodo.25904337)

[Download PDF](https://zenodo.org/records/25904337/files/Kelly-Ulam.pdf?download=1) · [LaTeX source](Kelly-Ulam.tex) · [Lean proof](KellyLean.zip) · [Numerical supplement](Numerical-supplement.zip)

The Kelly–Ulam reconstruction conjecture asks whether a finite simple graph on at least three vertices is determined, up to isomorphism, by the multiset of its unlabelled vertex-deleted subgraphs. This multiset is the vertex deck.

The paper proposes a proof when the rows of the walk matrix are pairwise distinct. For each pair of vertices there must be a length for which different numbers of walks start at the two vertices. The proof uses weighted subgraph counts recovered from the deck and imposes no rank condition on the walk matrix. The unrestricted conjecture remains open.

## Reading the paper

- **Sections 1–2** compare earlier results and explain how to recover weighted subgraph counts from the deck. Example 1.2 separates the hypothesis from several earlier sufficient conditions.
- **Sections 3–7** constrain the possible differences between two reconstructions and reduce the problem to three possible orders.
- **Sections 8–10** treat the three orders using residues and successive walk counts.
- **Section 11** describes the scope and reproducible checks. The proof uses [McKay’s Theorem 3.1(a)](https://arxiv.org/pdf/2102.01942#page=4) for orders four through thirteen.

## Verification

[Download the complete Lean 4.8.0 proof](KellyLean.zip) and start with `KellyLean/README.md`. The main theorem is `Kelly.kelly_ulam`. The formal proof uses formal power series and handles small orders directly. The printed proof follows a different argument in places.

[Download the numerical supplement](Numerical-supplement.zip) for the five Python checks and eight arithmetic Lean checks. These are separate from the full formal proof.

The [paper](paper/) and [verification](verification/) directories preserve the original Version 1 materials. The current Version 2 files are linked above.

## Authorship and AI assistance


Leandre Rutz directed the research throughout, focusing on walk counts across vertex-deleted subgraphs. He used OpenAI Codex (GPT-6.3 Astra) to propose key ideas, develop and check the mathematical arguments, identify related work and write and run the verification programs. Codex also drafted the manuscript and helped refine its structure and wording.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.
