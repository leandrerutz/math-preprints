# Constructing and checking examples

These are Python 3 programs using only the standard library. The recorded runs used Python 3.10.5. Run the commands from this directory. Nothing here is an input to Lean. The arguments in the paper work with arbitrary finite inputs. The tests check selected executions of the construction and numerical data in the manuscript.

## Quick check

```sh
python3 verify.py examples.json output.json paper-examples.json
python3 decompose.py input.json trial.json
python3 verify.py trial.json
python3 article.py ../paper/Bermond.tex printed.json
python3 verify.py printed.json
python3 choices.py ../paper/Bermond.tex
```

The first command checks 20 stored certificates, counting each entry, with 1,140 vertices and 7,008 edges in total. Overlap between examples is intentional. The second command constructs five cycles on the 27 vertices of the triangle times the complete graph on nine vertices. The fourth command reads typeset data from the TeX source. It checks the four-layer table and enlargement paths, the 27-vertex example, both opening sequences, the second diagram and the two successive insertions at the specified cut. Changes to the table formatting can require a corresponding change to this reader.

`choices.py` tries all 384 orders and orientations of the four pending edges for the second opening of the printed example. Every surviving chain is checked for its edge and vertex multiplicities, even when its last edge would join two pending components. The program builds the five-layer product for each completed schedule and checks it independently.

## Data

An input is a JSON object with fields `G` and `H`. Each field is a nonempty array of cyclic orderings of the same vertices, with no undirected edge repeated between the orderings in that factor. Use the consecutive integers from zero for each factor separately. Write each vertex once, leaving the return to the start implicit. For example, two triangle factors can be entered as

```json
{"G": [[0, 1, 2]], "H": [[0, 1, 2]]}
```

The output repeats the inputs and adds `product`, an array of cyclic orderings on the product. If the second factor has n vertices, the pair (g,h) is encoded by g*n+h. Integer division and remainder by n recover the coordinates. The original order of the factors is preserved when the constructor works internally with the factors interchanged.

`verify.py` imports no code from the constructor. It checks both input decompositions, every vertex permutation, the number of cycles and the full multiset of edges including all closing pairs. It builds the expected product directly by copying each edge of each factor at every vertex of the other. It accepts a single certificate or an array of certificates in each file. A successful run returns exit code zero.

`decompose.py` implements both parities, the layer insertions and grouping by cyclic distribution of the input cycles. It uses finite backtracking for the ordered selection. No running-time bound is claimed. The command-line entry point checks internal invariants and calls the separate validator before writing the result. Importing `decompose(G, H)` by itself returns the constructed dictionary. Call `verify` separately when using this interface.

## Longer tests

```sh
python3 tests.py
python3 transitions.py
python3 arrays.py
python3 rank_four.py
```

- `tests.py` checks 1,780 constructions, including 132 samples at rank four for all orders 9 through 20 and odd lengths 3 through 23. It checks both orders of 176 pairs with both ranks above one and requires five deliberately faulty certificates to be rejected. To regenerate sample files in a separate directory, run `python3 tests.py regenerated` and use the new input with `decompose.py`.
- `transitions.py` takes the choices of the constructor, reconstructs the exchanges one at a time, counts the circuits after each change and recovers the orientations of the insertion paths. It checks 2,182 plans and the four-layer cores for lengths 3 through 200. Its counters `dark_steps` and `light_steps` refer to the changes for Z and for the indexed owners, respectively.
- `arrays.py` computes ranks of boundary matrices over the two-element field. It exhausts the allowed conflicts on the minimum row sizes up to two rows and samples conflicts for three rows. Counts include repeated samples.
- `rank_four.py` enumerates 7,944 decompositions of the labelled nine-vertex complete graph with a fixed first cycle. Each remaining cycle starts at zero and takes the smaller of its two neighbors of zero first. These cycle edge sets are then sorted, removing permutations of the three cycles. No quotient by the dihedral symmetries of the fixed cycle is taken. For each input the script constructs and verifies products of lengths 3, 4, 5 and 6. A second check removes neighbors at each vertex and a separate run traces the exchanges and insertion at lengths 3 and 5. The exhaustion applies only to the normalized inputs. It leaves construction choices and graphs on 10 through 20 vertices outside that count.

The logs record the observed runs. Randomized choices use fixed seeds. Versions of Python can differ in their resulting choices. The counters for intermediate events need not be identical on other versions.

