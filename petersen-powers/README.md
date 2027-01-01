# Hamilton decompositions of every nontrivial Cartesian power of the Petersen graph

[Leandre Rutz](https://orcid.org/0009-0003-7637-1553) · Version 1 · 1 January 2027

[Zenodo](https://doi.org/10.5281/zenodo.25877280) · [Download PDF](https://zenodo.org/records/25877280/files/Rutz-Petersen-powers.pdf?download=1) · [LaTeX source](paper/Petersen-powers.tex) · [Certificate checker](verify.py) · [Verification log](verification.txt)

## The result

The Petersen graph has no Hamilton cycle. For every $r \ge 2$, its $r$-fold Cartesian power admits an edge partition into $\lfloor 3r/2 \rfloor$ Hamilton cycles and, when $r$ is odd, one perfect matching.

The square and cube suffice because every even exponent is a sum of twos and every odd exponent above one is three plus a sum of twos. In the odd case, remove the matching from the cube before applying the [Cartesian product theorem](../bermond/). The omitted copies of the matching cover each vertex exactly once. [Stong’s even-order case](https://doi.org/10.1016/0012-365X%2891%2990354-5) also applies throughout.

The note determines the exact range of exponents for existence. [Vine’s Corollary 1.4](https://doi.org/10.5281/zenodo.25800203) also estimates the number of decompositions for sufficiently large powers.

## Checking the certificates

Run the following command from this folder with Python 3. It uses only the standard library.

```sh
python3 verify.py
```

The checker reads the seven sequences of moves printed on page 2 directly from the LaTeX source. It builds each Cartesian power using the description of Petersen vertices as two-element subsets of a five-element set. Two vertices are adjacent when the subsets are disjoint.

| Power | Vertices | Hamilton cycles | Edges in cycles | Edges left |
| --- | ---: | ---: | ---: | ---: |
| Square | 100 | 3 | 300 | 0 |
| Cube | 1,000 | 4 | 4,000 | 500 |

Each cycle must visit every vertex once and return to its start. The checker rejects repeated edges and verifies that the remaining edges of the cube form a perfect matching. The [paper](paper/Petersen-powers.pdf) gives the argument for all higher powers.

To rebuild the PDF, run `cd paper` and then `tectonic Petersen-powers.tex`.

## Acknowledgements

OpenAI Codex constructed the cycle certificates, drafted the argument and wrote the verification code.

[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Preprint page](https://leandrerutz.github.io/math-preprints/petersen-powers.html)
