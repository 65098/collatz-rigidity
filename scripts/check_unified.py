"""Check toolchain, source inventory and identical bridge inputs after verification."""
from pathlib import Path
import os, subprocess, sys
root = Path(__file__).resolve().parents[1]
os.chdir(root)
sys.path.insert(0,str(root/'External'))
sys.dont_write_bytecode = True
import audit_all
work = (root/'External'/os.getenv('DENSITY_WORK','../.lake/density')).resolve()
pin = 'leanprover/lean4:v4.30.0-rc2'
for path in [root,root/'External',work/'upstream',work/'deps/mathlib']:
    if (path/'lean-toolchain').read_text().strip()!=pin:
        raise SystemExit(f'Toolchain mismatch in {path}')
for folder, manifest in [(root,'PaperI/sources.sha256'),(root/'Snapshot','../snapshot.sha256'),
                         (root/'External','originals.sha256'),(work,root/'External/archives.sha256')]:
    subprocess.run(['sha256sum','--quiet','--check',manifest],cwd=folder,check=True)
mods=set(audit_all.modules(root/'External'))
objects={p.stem for p in (work/'bridge').glob('*.olean')}
if mods!=objects:
    raise SystemExit(f'Bridge mismatch {mods ^ objects}')
local=list((work/'local').rglob('*.lean'))
if not local:
    raise SystemExit('Missing local bridge')
for path in local:
    rel=path.relative_to(work/'local')
    source=(root if rel.parts[0]=='Proofs' else root/'Snapshot')/rel
    if path.read_bytes()!=source.read_bytes() or not path.with_suffix('.olean').is_file():
        raise SystemExit(f'Stale local bridge {rel}')
print(f'{pin}, {len(mods)} External libraries, {len(local)} identical core sources')
