# Verification supplement

**The Kelly–Ulam reconstruction conjecture for graphs with distinct walk sequences**  
Leandre Rutz · working preprint · 28 December 2026

The manuscript proposes that every finite simple undirected graph on at least three vertices whose vertices have pairwise distinct walk sequences is reconstructible from its unlabelled vertex deck. The arguments in the paper carry the proof. These files supply numerical cross-checks and eight machine-checked deductions about integer bounds. The graph theorem has not been formalized or independently peer reviewed.

## How to reproduce the checks

Extract the complete folder. In that folder, use Python 3.10 or later with its standard library.

```sh
python3 -B run_checks.py
```

With Lean 4.14.0 on the search path, run both suites as follows.

```sh
python3 -B run_checks.py --lean
```

You can also pass the path to the Lean executable after `--lean`. No Mathlib or external data is required. The driver starts each Python program with assertions enabled and compares the output to the archived text, line by line. The precise presentation of the Lean axiom lists can vary between versions. Each program can also run separately. Keep WalkPoles.py next to WalkMoments.py.

## What was checked

| File | Test and limit | Transcript |
|---|---|---|
| [Examples.py](Examples.py) | Reconstructs the ten-vertex example from the specified edges. Checks identical walk matrices, rank eight and different neighbour degrees. For Example 1.2, checks distinction, column rank through length 2k and the explicit deletion map for k from 4 to 8. | [Output](examples.txt) |
| [WalkMoments.py](WalkMoments.py) | 29 graphs of orders 3–7 evaluated at t = 23. Compares 8,869 weighted counts from shuffled, separately relabelled cards against direct enumeration. | [Output](walk-moments.txt) |
| [WalkPoles.py](WalkPoles.py) | 59 graphs, including every isomorphism type of orders 3–5. Checks 12,096 entries of the formula with a variable pole and 114 weighted star sums against direct counts. Uses the preceding deck routine. | [Output](walk-poles.txt) |
| [EndRows.py](EndRows.py) | Checks 125,462 balanced strings up to sign for p from 3 to 9. For p from 3 to 60, checks 306,298 left omission pairs. Of these 696 pass the initial test. Pairing admissible ends and imposing symmetry gives 1,856 comparisons. | [Output](end-rows.txt) |
| [Residues.py](Residues.py) | Checks 13,950 derivative identities, 109 sign cases, 3,161 exterior and 1,384 interior parameter choices, 17,248 primitive tests, 4,800 local tests, 324 linear numerators and 6,552 endpoint truncations. Also checks the integer obstruction for degree gaps 2 and 3. | [Output](residues.txt) |
| [SizeChecks.lean](SizeChecks.lean) | Proves eight arithmetic implications over the integers and prints their axiom dependencies. Every graph or analytic premise is a hypothesis or lies outside the file. | [Output](size-checks.txt) |

The trial counts refer to different types of calculations, some on overlapping inputs. They should never be added up as a count of graphs or interpreted as a confidence level. The small-graph census cited by the paper was not rerun.

## Manuscript identity

The source used to build the preprint and the accompanying PDF are identified below by their SHA-256 hashes. The build was checked with Tectonic 0.17.0.

| File | SHA-256 |
|---|---|
| LaTeX source | `e9fa1b5bb05c192d8beefb1435fdbd2a048e0b1ba917bf48c3b78e73294fb6bb` |
| Distributed PDF | `39ae27cc044cf19421a662bbb797db316b35187512e9902389c7d2b1c57d8d2c` |

A rebuild may have different PDF metadata. The source hash identifies the precise version.
