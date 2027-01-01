# Šoltés’ problem and vertex deletion

[Question 13](https://doi.org/10.5281/zenodo.25615530) · [Question 14](https://doi.org/10.5281/zenodo.25615572) · [Python checks](checks.py) · [All papers](../)

The Wiener index is the sum of shortest-path distances over unordered pairs of vertices. Removing a vertex loses every distance involving it. Can the detours between surviving vertices more than compensate for this loss, whichever vertex is removed?

**Question 13.** Infinitely many cubic bipartite vertex-transitive graphs have the same strictly positive increase at every vertex. The proof estimates detours using the two largest parts of a random composition.

**Question 14.** No upper bound on minimum degree follows from an increase at every vertex. The construction uses words on a cycle to produce bipartite examples of arbitrarily large minimum degree, each connected after any one vertex deletion.

| | Question 13 | Question 14 |
| --- | --- | --- |
| Degree | Exactly three | Arbitrarily large minimum degree |
| Symmetry | Vertex-transitive | No transitivity requirement |
| Effect of deletion | The same positive increase at every vertex for sufficiently large members of the family | A positive increase at every vertex, which can depend on the vertex |
| Files | [Download 6-page PDF](https://zenodo.org/records/25615530/files/Question13.pdf?download=1) · [Source](Question13.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25615530) | [Download 11-page PDF](https://zenodo.org/records/25615572/files/Question14.pdf?download=1) · [Source](Question14.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25615572) |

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

The PDFs match the corresponding Zenodo records. The LaTeX files and finite checks accompany them here.

## Authorship and AI assistance

Leandre Rutz directed every stage of the research for both papers. He used OpenAI’s ChatGPT 6.3 Astra to help develop both constructions. For Question 13, it assisted with the proof relating detour lengths to the two largest gaps in a random composition. For Question 14, it helped check the detour arguments and counting estimates. He used OpenAI Codex to revise both abstracts and introductions for clarity.

The author independently verified every mathematical argument in both papers and takes full responsibility for their accuracy and content.
