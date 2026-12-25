"""Run the exact certificate from Section 3 of Leandre Rutz's preprint.

https://doi.org/10.5281/zenodo.25596293 (CC BY 4.0)
The guard and confirmation message are additions to the printed code.
"""
if not __debug__:
    raise RuntimeError("Run Python without -O so the certificate assertions execute.")

digits = "0123456789ABCDEFGHIJK"
cycle = (
    "KJIHGGFEDCBA988765320KKKJIHFEDCCBA98765443211",
    "KJJIHGFEDCBA9876553320KJIHHFFEDCBA98765432111",
    "KJIIHGFEEDBAA987654320KJIHGFEDCBAA97665432211",
)
assert len(set(cycle)) == 3
for i, word in enumerate(cycle):
    counts = [word.count(digit) for digit in digits]
    assert len(word) == 45 and min(counts) > 0
    assert counts[0] == 1 and counts[-1] > counts[0]
    if i == 0:
        assert sum(counts[:9]) == sum(counts[13:]) == 18
    ascending = "".join(sorted(word))
    image = int(ascending[::-1], 21) - int(ascending, 21)
    assert image == int(cycle[(i + 1) % 3], 21)
print("Verified the three base-21 transitions, regularity, and the two counts of 18.")
