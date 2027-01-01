"""Compile the External dependencies of Paper II without using project objects."""
import os
from pathlib import Path
import re
import subprocess
import sys
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parents[1]
work = Path(os.environ['DENSITY_WORK'])
out = work / 'bridge'
out.mkdir()
external = root / 'External'
core = set()
seen = set()
graph = TopologicalSorter()


def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(*name.split('.')).with_suffix('.lean')
    for base in [root / 'PaperII/lean', external, root / 'Snapshot', root]:
        source = base / rel
        if not source.is_file():
            continue
        if base == root or base == root / 'Snapshot':
            core.add(name)
            return  # Lake follows core imports.
        imports = re.findall(r'^\s*(?:public )?import[ \t]+([\w.]+)', source.read_text(), re.M)
        if base == external:
            graph.add(name, *(d for d in imports if (external / (d + '.lean')).is_file()))
        for dep in imports:
            visit(dep)
        return


for file in (root / 'PaperII/lean').glob('*.lean'):
    visit(file.stem)
if not core:
    raise SystemExit('Missing Paper II core dependencies')
subprocess.run(['lake', 'build', *sorted(core)], cwd=root, check=True)
paths = [out, root / '.lake/build/lib/lean', *sorted(work.glob('deps/*/.lake/build/lib/lean'))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
names = list(graph.static_order())
if not names:
    raise SystemExit('Missing Paper II bridge dependencies')
for name in names:
    print('Rebuilding', name, flush=True)
    subprocess.run(['lean', '-o', out / (name + '.olean'), name + '.lean'],
                   cwd=external, env=env, check=True)
sys.path.insert(0, str(external))
import audit_all
probe = work / 'PaperIIBridgeAudit.lean'
probe.write_text(audit_all.audit(names))
subprocess.run(['lean', probe.name], cwd=work, env=env, check=True)
print(f'Rebuilt {len(names)} External modules for Paper II', flush=True)
