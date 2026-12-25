# A base-21 Kaprekar cycle

[Paper](Kaprekar-Counterexample.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25596293) · [Original repository and LaTeX source](https://github.com/leandrerutz/kaprekar-counterexample) · [All papers](../)

A Kaprekar step sorts the digits of a number in descending and ascending order and subtracts the smaller arrangement from the larger one. Here three different base-21 numbers return to the starting point after three steps. In one of them, digits 0 through 8 and digits 13 through 20 each account for 18 positions. That equality contradicts the proposed condition.

The Zenodo record credits David Moore's earlier base-13 fixed-point example. This paper gives a nonconstant cycle and extends the example to every odd width of at least 45.

## Check the three transitions

From this folder, run the [Section 3 certificate](verify.py) with Python 3 and assertions enabled. It uses only the standard library.

```sh
python verify.py
```

The script checks exact integer differences, the period, regularity and the two counts of 18. Section 4 gives the argument for larger widths.

The PDF matches the Zenodo deposit, which includes the disclosure of computational assistance. The script adds an assertion guard and a success message to the printed certificate.
