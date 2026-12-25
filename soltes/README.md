# Šoltés’ problem and vertex deletion

[Question 13](Question13.pdf) · [Question 14](Question14.pdf) · [Python checks](checks.py) · [All papers](../)

The Wiener index $W(G)$ sums shortest-path distances over unordered pairs of vertices. Removing $v$ loses the sum of distances from $v$ to every other vertex, called its transmission $T(v)$. If the remaining pairs gain more than $T(v)$ in detours, the Wiener index increases.

Both papers arrange words around a cycle. A path must visit certain positions to change symbols. When only one interval can be skipped cheaply, avoiding a vertex on the rest of the route can force a long detour.

| | Question 13 | Question 14 |
| --- | --- | --- |
| Degree | Exactly three | Arbitrarily large minimum degree |
| Symmetry | Vertex-transitive | No transitivity requirement |
| Effect of deletion | The same positive increase at every vertex for sufficiently large members of the family | A positive increase at every vertex, which can depend on the vertex |
| Files | [6-page PDF](Question13.pdf) · [Source](Question13.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25615530) | [11-page PDF](Question14.pdf) · [Source](Question14.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25615572) |

Both constructions are bipartite and remain connected after any one vertex is deleted. The original Šoltés problem asks for equality after every deletion. These papers study strict increase.

## Related work

Stijn Cambie posed the two questions in [*Towards the essence of Šoltés’ problem*](https://arxiv.org/abs/2406.03451). His public repository also contains [a separate manuscript on Question 13](https://github.com/StijnCambie/AI-generated-papers/blob/main/nonverified/Soltes.pdf) in its `nonverified` folder.

## Run the checks

From this folder, use Python 3.10 or newer with assertions enabled. The script uses the standard library. The largest test builds a graph with 983,040 vertices.

```sh
python checks.py
```

- **Question 13**. The script counts compositions through size 160, checks Taylor coefficients through degree 99 and tests selected shortest paths for $k=13$ and $k=15$.
- **Question 14**. It checks the counting bound with exact arithmetic, enumerates deletions in four small models and tests a two-gap graph on 176,128 vertices.

The last two output lines report 40 increments of six and 48 increments of four, respectively. These are examples of forced detours. The asymptotic claims require the proofs in the papers.

## Build the papers

Run these commands from this folder with Tectonic. Each source includes its figure and bibliography. The output goes into a separate directory to preserve the archived PDFs.

```sh
mkdir build
tectonic --outdir build Question13.tex
tectonic --outdir build Question14.tex
```

The two PDFs are the original Zenodo deposits. The LaTeX files and finite checks accompany them here. Both papers acknowledge ChatGPT assistance.
