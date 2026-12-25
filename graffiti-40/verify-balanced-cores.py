"""Independent check of both finite enumerations in Lemma 4.3.
Prepared with OpenAI Codex. Python 3.10+, standard library.
Usage: python verify-balanced-cores.py PATH_TO_GENBG PATH_TO_COMPILED_CHECKER
"""
from itertools import product
import subprocess
import sys
from pathlib import Path

def run(m, a, b):
    flags = ["-qg"]
    if a == b == 0:
        flags.append("-c")
    if m == 7:
        flags.append(f"-D{4-b}:{4-a}")
        if a == b == 0:
            flags.append("-d1:1")
    cmd = [genbg, *flags, str(m-a), str(m-b)]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE) as gen:
        try:
            result = subprocess.run([checker, str(m), str(a), str(b)],
                                    stdin=gen.stdout, stdout=subprocess.PIPE, check=True)
        finally:
            gen.stdout.close()
        if gen.wait() != 0:
            raise RuntimeError(f"genbg failed: {cmd}")
    total, tested = map(int, result.stdout.split())
    print(f"m={m} a={a} b={b} generated={total} tested={tested}")
    return total, tested

if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    genbg, checker = (str(Path(x).resolve(strict=True)) for x in sys.argv[1:])
    if run(6,0,0) != (194203,194203):
        sys.exit("Unexpected 6+6 count")
    totals = tuple(map(sum,zip(*(run(7,a,b) for a,b in product(range(5),repeat=2)))))
    print("7+7 totals:", totals)
    if totals != (1566381,54106):
        sys.exit("Unexpected 7+7 counts")
    print("All checks passed.")
