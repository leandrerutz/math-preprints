"""Replay the unmodified Bermond, Orders and SmallRank modules with Lean4Lean.

This optional check uses the Lean 4.8.0 toolchain already selected by the
project, two pinned upstream source archives and a system C compiler.
Run from the lean directory after 'lake build'.
No source, proof or test results are sent to any server.
"""
from pathlib import Path
import hashlib
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AUX = Path(__file__).resolve().parent
SOURCES = {
    'l4l': ('digama0/lean4lean', '05b1f4a68c5facea96a5ee51c6a56fef21276e0f',
            '074bafa54ee2f5960be0ee908034d6ebde034c6acb88839f19f2deddf66f40b7'),
    'std': ('leanprover-community/batteries', '3025cb124492b423070f20cf0a70636f757d117f',
            '6f4da50c9d7c5ba264c07c574c8e6418a82af662e62bbb6ad720bbaa92bbc93f')
}
TARGETS = [('Bermond', 'Bermond.hamiltonDecomposition_boxProd'),
           ('Orders', 'Orders.product'),
           ('SmallRank', 'SmallRank.rankFour')]


def run(*a, cwd=ROOT, env=None, **kw):
    return subprocess.run(list(map(str, a)), cwd=cwd, env=env, check=True, **kw)


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def get_sources(base):
    for folder, (project, rev, digest) in SOURCES.items():
        dest = base / folder
        dest.mkdir()
        tgz = base / (folder + '.tar.gz')
        print('Retrieving', project, rev, flush=True)
        run('curl', '-fsSL', '--retry', '2', '--max-time', '180',
            f'https://codeload.github.com/{project}/tar.gz/{rev}', '-o', tgz)
        require(hashlib.sha256(tgz.read_bytes()).hexdigest() == digest,
                'Source archive hash mismatch for ' + project)
        run('tar', '-xzf', tgz, '--strip-components=1', '-C', dest)


def build(base, sysroot):
    src = base / 'l4l'
    std = base / 'std'
    # The upstream dependency is resolved to the exact local copy pinned
    # in the upstream manifest. No Lean4Lean library sources are altered.
    manifest = src / 'lake-manifest.json'
    require(SOURCES['std'][1] in manifest.read_text(), 'different upstream std pin')
    manifest.rename(src / 'upstream-manifest.json')
    config = src / 'lakefile.lean'
    lines = config.read_text().splitlines()
    config.write_text('\n'.join('require std from "../std"' if z.startswith('require std ')
                                else z for z in lines) + '\n')
    src_main = (src / 'Main.lean').read_text()
    # Use upstream dependency ordering, recursor checks and kernel calls.
    # Only the command-line entry point is replaced by the target driver.
    (src / 'Recheck.lean').write_text(src_main[:src_main.index('/--\nRun as e.g.')]
                                      + (AUX / 'driver.inc').read_text())
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_SYSROOT'] = str(sysroot)
    env['PATH'] = str(sysroot / 'bin') + os.pathsep + env['PATH']
    run('lake', 'update', cwd=src, env=env)
    run('lake', 'build', 'Main:olean', cwd=src, env=env)
    run('lake', 'env', 'lean', '-c', 'Recheck.c', 'Recheck.lean', cwd=src, env=env)
    c = [src / 'Recheck.c']
    for path in [src / '.lake/build/ir/Lean4Lean', std / '.lake/build/ir']:
        c.extend(sorted(path.rglob('*.c')))
    compiler = os.environ.get('CC') or ('/usr/bin/clang' if Path('/usr/bin/clang').is_file()
                                        else shutil.which('cc'))
    require(compiler, 'a system C compiler is needed')
    exe = base / 'recheck'
    library = sysroot / 'lib/lean'
    run(compiler, '-O2', '-I', sysroot / 'include', *c, '-L', library,
        '-lleanshared', '-Wl,-rpath,' + str(library), '-o', exe, cwd=src, env=env)
    return exe, env

def main():
    ver = run('lean', '--version', capture_output=True, text=True).stdout.strip()
    require('version 4.8.0,' in ver, 'Run inside the Lean 4.8.0 project')
    print(ver, flush=True)
    for module, _ in TARGETS:
        require((ROOT / '.lake/build/lib' / (module + '.olean')).is_file(),
                'Compile ' + module + '.lean first, following the README')
    prefix = run('lean', '--print-prefix', capture_output=True, text=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix='alternate-', dir=ROOT / '.lake/build') as d:
        base = Path(d)
        get_sources(base)
        exe, env = build(base, Path(prefix))
        for module, target in TARGETS:
            log = base / (module + '.log')
            try:
                with log.open('w') as stream:
                    run('lake', 'env', exe, module, target, env=env, stdout=stream,
                        stderr=subprocess.STDOUT)
            finally:
                lines = log.read_text().splitlines()
                print('\n'.join(lines[-9:]), flush=True)
            require('adding thmDecl ' + target in lines, 'target was not checked')
            require('Checked ' + target + ' in an initially empty environment' in lines,
                    'missing success confirmation')
            require(sum('rejected Review.' in l for l in lines) == 4,
                    'a negative control was not rejected')
            print('PASS', target, flush=True)


if __name__ == '__main__':
    main()


