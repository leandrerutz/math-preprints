# Hamilton decompositions of Cartesian products

This package accompanies Leandre Rutz's *Hamilton decompositions of Cartesian products*. The proof is in **Bermond.lean**. It contains the full product theorem in a single source file. The only imports are part of mathlib. This is a research draft for review. OpenAI Codex assisted throughout the development of the construction and the formalization. No submission or independent peer review is implied.

## Read the statement first

The public theorem is `Bermond.hamiltonDecomposition_boxProd`. Its statement and specification are in sections 34 and 35. A graph of type `SimpleGraph V` has a decomposition of rank r if there are r closed walks in the graph, each a cycle that visits every vertex, and every unordered edge belongs to precisely one of the walks. The vertices have finite types. The only numerical conditions in the theorem are positivity of the two ranks. The conclusion uses mathlib's `SimpleGraph.boxProd`.

**Check.lean** states coverage and disjointness separately using the library's graphs, walks and edge sets. It proves that this formulation is equivalent to the public definition, then derives `Review.product_partition`. It also prints the product definition, theorem types and axiom dependencies.

**Orders.lean** imports Bermond. It gives a second specification using only cyclic lists of vertices and adjacency relations. The theorem `Orders.Comparison.equivalent` proves both directions between these two definitions of decomposition. The public theorem `Orders.product` writes the two possible changes of coordinate explicitly.

**SmallRank.lean** imports Orders. It defines the usual cycle on the integers from zero through m−1 by successive pairs and the wrap edge. It proves that the increasing cyclic ordering decomposes this graph. The named corollary `SmallRank.rankFour` gives five Hamilton cycles for every m at least three and every finite simple H with a decomposition of rank four. No assumption on parity or on the order of H is needed. It thus includes all the orders 9 through 20.

## Reproduce the check

Use Lean and Lake through [elan](https://github.com/leanprover/elan), a working Git installation and a POSIX shell in this directory. The toolchain file specifies Lean 4.8.0. The supplied manifest fixes mathlib at release v4.8.0, commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`, and pins its six dependencies. Keep the manifest. The first run needs network access to the release repositories and the mathlib cache.

```sh
lean --version
lake build Cache.Main:olean
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(cat imports.txt)
lake build
lake env lean Check.lean
lake env lean --run Replay.lean
lake env lean --run Replay.lean Orders
lake env lean --run Replay.lean SmallRank
```

The first two Lake commands populate just the compiled dependencies for the imports listed in the proof. Running the cache program through the interpreter also works on the tested Apple Silicon system where the older native cache executable could not start. If the matching dependencies are already built, start with `lake build`. The default build includes all three proof modules. The last three commands provide additional audits. All commands should exit successfully.

The theorem and the separate specification check should report just `propext`, `Quot.sound` and `Classical.choice`, in any order. The proof uses no external graph search, native evaluation tactic, custom axioms or unfinished proof steps. The proposition is existential and this file does not run a graph constructor.

## What Replay.lean checks

This optional script imports Lean and its replay library. It reads the newly built object file, loads the proof's library imports and replays all logical declarations in the proof module. It rejects a local axiom. It then traces the target's dependency closure, including types and bodies. It checks every encountered axiom against the three above and rejects any unsafe or partial dependency. Finally it uses `Lean.Environment.replay` on this closure with an initially empty environment at trust level zero. The proof module itself never imports this script.

The argument to the script selects the target. Without an argument it selects Bermond.

| Module | Local logical declarations | Dependency closure |
|---|---:|---:|
| Bermond | 1,244 | 6,902 |
| Orders | 22 | 6,934 |
| SmallRank | 10 | 6,955 |

The first count omits compiler-generated implementation helpers marked unsafe or partial, as does Lean's replay API. The second pass starts again without importing any precompiled mathematical declarations into its checking environment. This is a second use of Lean's kernel. It shares the kernel's trust assumptions with the original build.

## Optional additional checker

Run the following command after the standard build, from this directory.

```sh
python3 alternate/replay.py
```

This checks all three results with [Lean4Lean](https://github.com/digama0/lean4lean/tree/05b1f4a68c5facea96a5ee51c6a56fef21276e0f). It uses the official 4.8.0 toolchain, Python 3, curl, tar and a system C compiler. It was tested on Apple Silicon with Python 3.10.5 and Apple clang. Set CC to the path of a compatible C compiler if needed. Other platforms may need different linker options.

The script downloads two upstream source archives and checks their SHA-256 digests before unpacking. It uses the revision of the standard library fixed by the upstream manifest. It resolves that dependency locally and retains the original Lean4Lean checking code. The small driver in `alternate/driver.inc` replaces its command-line entry point. The proof files stay local. Temporary builds go under `.lake/build`.

For each target the driver reads the compiled theorem and replays its dependencies from an empty environment. It requires the rechecked theorem to have the same type and proof term and checks the resulting axiom list. The resulting environments contained 7,106, 7,138 and 7,159 constants respectively. These counts measure the entire resulting environments, a different quantity from the dependency counts above. The driver also deliberately corrupts the proof body and then the claim in two separate in-memory declarations. Both Lean4Lean and Lean's own kernel must reject each with a type mismatch. The report in `alternate/checks.txt` records the successful run.

The two checkers have different implementations. They share the Lean environment, object loader, runtime and logical framework. Three targets test three readings or consequences of the same proof.

## Source map

| Sections | Role |
|---|---|
| 01, 16–19 | Pivot chains, protected edges and reassembling paths |
| 02–04 | Binary chains, array bound and independent representatives |
| 05–09 | Finite sums, path operations, insertion and reduction |
| 10–12 | Ordered block, selected links and endpoint transport |
| 13–15 | Four-layer construction and all even lengths |
| 20 | Second opening and insertion at the two-endpoint cut |
| 21–26 | Rooted forest, last move, ordered marks and labels |
| 27–31 | Three-layer owner circuits, exact coverage and all odd lengths |
| 32 | Combination of the two branches for arbitrary ranks |
| 33–35 | Product adjacency, standard walks, encoding, decoding and theorem |

`checks.txt` records the original clean build of the main file and statement check. The extended package adds `orders.txt`, `smallrank.txt` and `rebuild.txt` for the two companion files, all three standard replays and a fresh project build. `SHA256SUMS` covers the source and supporting files. Verify it from the unzipped directory with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.


