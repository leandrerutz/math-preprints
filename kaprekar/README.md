# A base-21 Kaprekar cycle

[Download PDF](https://zenodo.org/records/25596293/files/Kaprekar-Counterexample.pdf?download=1) · [Zenodo](https://doi.org/10.5281/zenodo.25596293) · [Original repository and LaTeX source](https://github.com/leandrerutz/kaprekar-counterexample) · [All papers](../)

Kay and Downes-Ward proposed a digit-count inequality for regular Kaprekar cycles in bases congruent to 1 modulo 4. In base 21, a 45-digit cycle of exact period three violates condition (15). In one member, the digits 0 through 8 and the digits 13 through 20 each account for 18 positions.

A Kaprekar step sorts the digits both ways and subtracts the ascending arrangement from the descending one. The paper verifies the three steps and extends the construction to every odd width of at least 45. David Moore’s earlier base-13 example is a fixed point.

## Check the three transitions

From this folder, run the [Section 3 certificate](verify.py) with Python 3 and assertions enabled. It uses only the standard library.

```sh
python verify.py
```

The script checks exact integer differences, the period, regularity and the two counts of 18. Section 4 gives the argument for larger widths.

The PDF matches the Zenodo deposit. The script adds an assertion guard and a success message to the printed certificate.

## Authorship and AI assistance

Leandre Rutz directed the research throughout. He used OpenAI Codex to write the search program that found the base-21 cycle, check the cycle with separate implementations and draft and revise the paper. Rutz also checked the digit counts in the other two members of the cycle.

The author independently verified every mathematical argument and takes full responsibility for the accuracy and content of the paper.
