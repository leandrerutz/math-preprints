"""Re-elaborate every proof module in an empty directory and audit dependencies.
Run with 'lake env python3 verify.py' after fetching the pinned mathlib cache.
"""
from pathlib import Path
import concurrent.futures
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = [ROOT / "Grid.lean", *sorted((ROOT / "Grid").glob("*.lean"))]
AUDIT = ROOT / "Audit.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.8.0," not in version:
        raise SystemExit("Use the Lean version in lean-toolchain.")
    files = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p.relative_to(ROOT)
             for p in SOURCES}
    dep = {m: set(re.findall(r"^import (Grid[.\w]*)", (ROOT / p).read_text(), re.M))
           for m,p in files.items()}
    for p in [*SOURCES, AUDIT]:
        if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b", p.read_text()):
            raise SystemExit("Unexpected proof escape or axiom in " + p.name)
    with tempfile.TemporaryDirectory(prefix="grid-lean-") as directory:
        root = Path(directory)
        (root / "Grid").mkdir()
        for p in [*SOURCES, AUDIT]:
            shutil.copyfile(p, root / p.relative_to(ROOT))
        env = os.environ.copy()
        paths = []
        for x in env.get("LEAN_PATH","").split(os.pathsep):
            if not x:
                continue
            path = Path(x).resolve()
            if path == ROOT or (path / "Grid.olean").exists() or (path / "Grid").exists():
                continue
            paths.append(str(path))
        env["LEAN_PATH"] = os.pathsep.join([str(root), *paths])
        def check(args):
            proc = subprocess.run(["lean","-j","2","-DwarningAsError=true",*args],
                cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            return proc.stdout
        def build(name):
            p = files[name]
            msg = check(["-o",str(p.with_suffix(".olean")),str(p)])
            if msg.strip():
                raise RuntimeError(msg)
            print("Checked",p,flush=True)
        finished = set()
        poolsize = int(os.environ.get("GRID_JOBS","3"))
        with concurrent.futures.ThreadPoolExecutor(max_workers=poolsize) as pool:
            busy = {}
            while len(finished)<len(files):
                for m in files:
                    if m not in finished and m not in busy and dep[m]<=finished:
                        busy[m]=pool.submit(build,m)
                if not busy:
                    raise RuntimeError("Missing or circular import")
                ready = concurrent.futures.wait(busy.values(),
                    return_when=concurrent.futures.FIRST_COMPLETED).done
                for m in list(busy):
                    if busy[m] in ready:
                        busy.pop(m).result()
                        finished.add(m)
        print("All",len(files),"modules checked from source.",flush=True)
        report = check(["Audit.lean"])
        print(report, end="")
        expected = re.findall(r"^#print axioms ([\w.]+)", AUDIT.read_text(), re.M)
        declarations = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", report)
        if not expected or [n for n,_ in declarations] != expected:
            raise RuntimeError("Incomplete axiom report")
        for name, axioms in declarations:
            extra = {a.strip() for a in axioms.split(",")} - ALLOWED
            if extra:
                raise RuntimeError("Unexpected dependencies in " + name + " " + str(extra))
        print("PASS.",len(declarations),"dependency checks. No extra axioms.")

if __name__ == "__main__":
    run()
