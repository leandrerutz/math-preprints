# Hamilton decompositions of Cartesian products with the infinite square grid

**Leandre Rutz**  
Lean 4.8.0 with mathlib v4.8.0

This is the Lean source supplement to the manuscript of the same title. Begin with [Grid/Main.lean](Grid/Main.lean) for the two central results. [Grid.lean](Grid.lean) also gives the formulations using mathlib simple graphs and spanning closed walks.

## What was proved

Let F be a nonempty finite simple graph with a decomposition into s Hamilton cycles. Let G and H have decompositions into p and q spanning double rays. All ranks are positive and finite. The graph F □ G □ H admits exactly continuum many isomorphism classes of decompositions into s + p + q spanning double rays. Isomorphisms may move every vertex and permute the parts.

Taking the two infinite factors to be the integer path gives F □ L, where L is the infinite square grid. In particular every Cₘ □ L for m ≥ 3 admits a decomposition into three spanning double rays. Odd lengths are included.

| Manuscript | Declaration | Source |
|---|---|---|
| Theorem 1.1 | Grid.infinite_grid, Grid.grid_existence | [Main](Grid/Main.lean) |
| Theorem 1.2 | Grid.infinite_product | [Main](Grid/Main.lean) |
| Explicit cycle cases | Grid.cycle_grid, Grid.three_rays | [Consequences](Grid/Consequences.lean) |
| Statements for mathlib SimpleGraph | Grid.square_grid, Grid.mixed_product | [Grid](Grid.lean) |
| Parity obstruction for a cycle times the integer path | Grid.Parity.cylinder_even | [Parity](Grid/Parity.lean) |
| Proposition 2.1 | Grid.World.product_criterion | [Criterion](Grid/Criterion.lean) |
| Ordered selection and its application | Cells.ordered, Grid.selection | [Ordered](Grid/Ordered.lean), [Selection](Grid/Selection.lean) |
| First-factor colouring | Grid.Cuts.criterion | [Connect](Grid/Connect.lean) |
| Covering lemma | Grid.Plane.cover, Grid.Red.cover | [Cover](Grid/Cover.lean), [Join](Grid/Join.lean) |
| Protected finite witnesses | Grid.retain | [Retention](Grid/Retention.lean) |
| Limits and unrooted cardinality | Grid.limHamilton, Grid.limRooted, Grid.continuum_of_cover | [Limit](Grid/Limit.lean), [Counting](Grid/Counting.lean) |
| Fixed initial finite pattern | Grid.protected_product | [Grid](Grid.lean) |
| Integer lattices | Grid.lattice_product | [Consequences](Grid/Consequences.lean) |
| Abelian Cayley graphs and one end | Grid.cayley_application | [Cayley](Grid/Cayley.lean), [Ends](Grid/Ends.lean) |
| Additional finite factors | Grid.finite_product | [Bridge](Grid/Bridge.lean) |
| Eleven-vertex example and factorisation | Grid.Example.seven, Grid.Example.rigidity | [Example](Grid/Example.lean), [Rigidity](Grid/Rigidity.lean) |

## Reproduce the checks

Use a Lean installation managed by elan, Git, and Python 3. Run these commands in the directory containing this file.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The pinned manifest selects mathlib commit b5eba595428809e96f3ed113bc7ba776c5f801ac. The first run needs access to the dependencies. For a fresh source check, use the following command after fetching the cache.

```sh
lake env python3 verify.py
```

The verifier creates a temporary directory, copies just the Lean sources and invokes Lean in dependency order. It drops pre-existing project builds from the search path and treats compiler warnings as errors. It then runs [Audit.lean](Audit.lean), checks every named dependency report against an allowlist and rejects proof placeholders. The optional GRID_JOBS variable sets the maximum number of concurrent Lean processes. The default is three.

The recorded build used the pinned Lean executable and a local copy of the exact dependency sources and mathlib object cache. [Verification.txt](Verification.txt) records the source build, definitions, theorem types and axiom checks. The permitted axioms are propositional extensionality, classical choice and the quotient soundness principle. The argument is classical and proves existence. It does not compute a complete infinite colouring.

## Reading the specifications

* [Core](Grid/Core.lean) defines undirected edge partitions using symmetric adjacency, exactly two distinct neighbours at each vertex, exhaustive coverage and uniqueness. Looplessness is supplied by the graph hypotheses. Bounded walks allow waiting, so the bound is an upper bound on the number of edges.
* [Lines](Grid/Lines.lean) defines a double ray using a bijection from the integers and the exact neighbour relation in both directions. [Factors](Grid/Factors.lean) constructs such coordinates from infinite connected 2-regular components. The final count explicitly requires a double ray for every colour.
* [Transport](Grid/Transport.lean) defines the count as the cardinal of a quotient. [Limit](Grid/Limit.lean) defines the isomorphism with a vertex equivalence and a colour equivalence. There is no root in the quotient.
* [World](Grid/World.lean) specifies admissibility and the one-colour conclusion. A witness includes finite reachability by [legal square switches](Grid/Batch.lean) avoiding the protected set. The switch itself permutes the two colours exactly on the four sides.
* [FiniteProduct](Grid/FiniteProduct.lean) and [Ordered](Grid/Ordered.lean) contain the earlier finite proof split after Chapter 4. The central infinite proof uses the ordered selection lemma. The whole finite product theorem is applied for the additional finite-factor consequence. The four tours used in the example are stored as inverse position tables and checked by kernel reduction.

## Acknowledgements

Leandre Rutz directed the research, helped develop the proof and checked the arguments. He used OpenAI Codex to help develop the switching and counting arguments, draft and revise the manuscript, write finite tests and formalise the proof in Lean 4.

The source checks establish the formal statements relative to the stated foundations. They do not establish priority or constitute peer review.

The finite-product proof and its ordered selection lemma are adapted from Leandre Rutz, [Bermond’s conjecture (1978) on Hamilton decompositions of Cartesian products](https://doi.org/10.5281/zenodo.25690318), 2026. They are split between Grid/Ordered.lean and Grid/FiniteProduct.lean. The deposited material is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licences.
