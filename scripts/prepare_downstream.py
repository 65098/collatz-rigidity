"""Expose verified objects to Lake without changing the core package search path."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
paper = sys.argv[1]
if paper not in ('PaperI', 'PaperII'):
    raise SystemExit('Expected PaperI or PaperII')
os.chdir(root)
lake = root / '.lake'
lake.mkdir(exist_ok=True)
work = lake / 'proof-inputs'
exports = lake / 'paper-imports'
manifest = exports / f'{paper}.sha256'
out = root / 'downstream/.lake/build/lib/lean'
out.mkdir(parents=True, exist_ok=True)


def check(path, cwd=root):
    subprocess.run(['sha256sum', '--quiet', '-c', path], cwd=cwd, check=True)


# The caller can be an unrelated Lake project. Keep its package paths out
# of the nested verifier and serialize both paper jobs with the root targets.
for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'DENSITY_LEAN_BIN', 'LAKE_BUILD_DIR',
            'LAKE_PACKAGES_DIR', 'ACCEPT_PAPER'):
    os.environ.pop(key, None)
with (lake / 'paper-verification.lock').open('a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    if not manifest.exists():
        subprocess.run(['bash', 'verify_path.sh', paper], check=True)
    try:
        check(manifest)
        check(root / paper / 'sources.sha256')
        check(root / 'scripts/bridge.sha256')
        check('snapshot.sha256', root / 'Snapshot')
        check(root / 'scripts/objects.sha256', work)
    except (subprocess.CalledProcessError, OSError):
        raise SystemExit(f'Invalid import cache or sources. Rebuild {paper} from a clean checkout.')

    # Mirror the verifier's precedence, particularly for ResidueBudget and
    # FloorLadder. Lake builds Collatz itself from the wrapper sources.
    links = {}
    for base in (exports, work / 'bridge', lake / 'build/lib/lean',
                 work / 'upstream/.lake/build/lib/lean', *sorted(work.glob('deps/*/.lake/build/lib/lean'))):
        if not base.is_dir():
            continue
        for src in base.iterdir():
            if src.name == 'Collatz':
                continue
            if src.is_dir() or src.suffix in ('.olean', '.ir', '.private', '.server'):
                links.setdefault(out / src.name, os.path.relpath(src, out))
    for dst in out.iterdir():
        if dst.is_symlink() and dst not in links:
            dst.unlink()
    for dst, target in links.items():
        if dst.is_symlink() and os.readlink(dst) == target:
            continue
        if dst.exists() and not dst.is_symlink():
            raise SystemExit(f'Unexpected file in downstream cache: {dst}')
        temp = dst.with_name(f'.{dst.name}.{os.getpid()}')
        temp.symlink_to(target)
        temp.replace(dst)
