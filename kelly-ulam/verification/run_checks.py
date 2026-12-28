"""Replay the numerical tests and optionally Lean 4.14.0. No network access."""
import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TESTS = [
    ("Examples.py", "examples.txt"),
    ("WalkMoments.py", "walk-moments.txt"),
    ("WalkPoles.py", "walk-poles.txt"),
    ("EndRows.py", "end-rows.txt"),
    ("Residues.py", "residues.txt"),
]

def run(command, transcript):
    result = subprocess.run(command, cwd=ROOT, capture_output=True,
                            encoding="utf-8", env=dict(os.environ,
                            PYTHONOPTIMIZE="0", PYTHONUTF8="1"))
    if result.returncode or result.stderr:
        sys.exit(result.stdout + result.stderr + f"\nFailed on {command[-1]}")
    old = (ROOT / transcript).read_text(encoding="utf-8").splitlines()
    new = result.stdout.splitlines()
    if old != new:
        sys.exit("\n".join(difflib.unified_diff(old, new, transcript, "rerun")))
    print(f"PASS  {command[-1]} matches {transcript}", flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", nargs="?", const="lean", metavar="BINARY",
                        help="also check SizeChecks.lean with Lean 4.14.0")
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        sys.exit("Use Python 3.10 or later.")
    for program, reference in TESTS:
        run([sys.executable, "-B", program], reference)
    if args.lean:
        binary = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
        run([binary, "SizeChecks.lean"], "size-checks.txt")
    else:
        print("Lean skipped. Use --lean to include the eight conditional integer lemmas.")
    print("These checks do not certify the full proof.")
