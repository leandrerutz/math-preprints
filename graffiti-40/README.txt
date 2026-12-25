Computational supplement to Leandre Rutz
Induced forests, simple 2-matchings, and path covers in Graffiti.pc Conjecture 40
Manuscript dated 4 December 2026

Scope
These are independent implementations prepared and run with OpenAI Codex
for the Zenodo deposit. They implement the enumerations described in
Lemmas 4.3 and 4.4. They are not the original source files used while
writing the manuscript. The checks cover the finite computations only.
They do not certify the surrounding reductions or the other theorems.

Requirements
Use a GCC or Clang compiler with C++17 support, Python 3.10 or later
(standard library only), and the genbg program from nauty and Traces.
The reproduction used nauty 2.9.3, Python 3.13 and Clang via Zig 0.13.
Obtain genbg from https://pallini.di.uniroma1.it/ and follow its build
instructions. See reference [8] in the manuscript for nauty.

Example commands for a POSIX shell in the directory containing these files
(replace /path/to/genbg with the actual executable path)

g++ -O3 -std=c++17 verify-balanced-cores.cpp -o cores
g++ -O3 -std=c++17 verify-attachments.cpp -o attachments
python3 verify-balanced-cores.py /path/to/genbg ./cores
./attachments

Lemma 4.3
The Python driver requests graph6 output from genbg with ordered parts
and passes it directly to the C++ program. Use plain genbg without
canonical relabelling or a graph6 header. The C++ program exits with
a nonzero status on a failed check. The driver also checks the totals.

6 + 6     194203 connected graphs. Each has a spanning path or an
          induced forest of order at least 9.
7 + 7     1566381 matrices before filtering. The 54106 candidates that
          pass the connectivity and nonedge tests each have an induced
          forest of order at least 10. The complete graph K7,7 is
          handled separately in the manuscript.

Lemma 4.4
The C++ program builds the labelled bases, checks for a path cover and
bounds the allowable completions using induced forests. It reports the
adjacency masks and exits unsuccessfully if a counterexample is found.
As in the manuscript, the last two rows correspond respectively to a
prescribed pair in X and a prescribed row at the outside column.

(a,b,o)   bases   nodes   paths   forests   branching
(5,5,2)     100     100      95         5           0
(5,6,2)     225     225     218         7           0
(5,7,2)    1575    1575    1562        13           0
(4,5,3)   44160   44160   44160         0           0
(4,5,3)   14720   14936   14682       220          34

All five rows reproduced the counts on page 8. Branch counts can depend
on which induced forest is selected. This implementation scans vertex
masks in increasing integer order.
