"""Build Paper II and local supplements against precompiled dependencies."""
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path

root = Path(__file__).resolve().parents[1]
os.chdir(root)
# The final audit runs outside the checkout, where elan cannot discover lean-toolchain.
os.environ['ELAN_TOOLCHAIN'] = (root / 'lean-toolchain').read_text().strip()
src = root / 'Supplements'
work = (root / 'External' / os.getenv('DENSITY_WORK', '../.lake/density')).resolve()
lean = str(Path(os.environ['DENSITY_LEAN_BIN']).resolve() / 'lean') if os.getenv('DENSITY_LEAN_BIN') else 'lean'
version = subprocess.check_output([lean, '--version'], text=True).strip()
print(version, flush=True)
if 'version 4.30.0-rc2,' not in version or '3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc' not in version:
    raise SystemExit('Unexpected Lean build')
subprocess.run(['sha256sum', '--quiet', '-c', 'PaperI/sources.sha256'], check=True)
subprocess.run(['sha256sum', '--quiet', '-c', 'Supplements/sources.sha256'], check=True)
files = {p.stem: p for p in src.glob('*.lean')}
if sorted(str(p.relative_to(root)) for p in files.values()) != sorted(
        line.split()[1] for line in (src / 'sources.sha256').read_text().splitlines()):
    raise SystemExit('Supplement inventory mismatch')
paper = sorted((root / 'PaperI/sources.sha256').read_bytes().splitlines())
# Traverse project imports only. Upstream and external objects are read-only.
core = root / '.lake/build/lib/lean'
seen = set()
targets = set()


def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(*name.split('.')).with_suffix('.lean')
    for base in (src, root / 'PaperI/lean', root / 'External', root / 'Snapshot', root):
        path = base / rel
        if not path.is_file():
            continue
        if base in (root, root / 'Snapshot'):
            targets.add(name)
        for dep in re.findall(r'^\s*(?:public )?import[ \t]+([\w.]+)', path.read_text(), re.M):
            visit(dep)
        break


for module in files:
    visit(module)
if 'Proofs.Bridge' not in targets or 'FinalGoal' not in seen:
    raise SystemExit('Missing main proof path')
print('Core imports:', len(targets), flush=True)
build_env = os.environ.copy()
if os.getenv('DENSITY_LEAN_BIN'):
    build_env['PATH'] = str(Path(lean).parent) + os.pathsep + build_env['PATH']
subprocess.run(['lake', 'build', *sorted(targets)], env=build_env, check=True)
if os.getenv("PAPER_USE_BRIDGE") == "1":
    subprocess.run(["python3", "PaperI/verify.py"], env=build_env, check=True)
candidates = ([Path(os.environ['ACCEPT_PAPER']).resolve()] if os.getenv('ACCEPT_PAPER')
              else sorted((root / '.lake/paper1').glob('build-*'), key=lambda p: -p.stat().st_mtime))
stage = next((p for p in candidates if (p / 'sources.sha256').is_file()
              and sorted((p / 'sources.sha256').read_bytes().splitlines()) == paper), None)
if stage is None:
    raise SystemExit('Missing matching Paper I build')
paths = [stage, work / 'bridge', core, work / 'upstream/.lake/build/lib/lean',
         work / 'local', *sorted(work.glob('deps/*/.lake/build/lib/lean'))]

def verify_group(src, files):
    print('Checking', src.relative_to(root), flush=True)
    graph = TopologicalSorter()
    for name, path in files.items():
        source = path.read_text()
        if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b', source):
            raise SystemExit(f'Forbidden token in {name}')
        graph.add(name, *(set(re.findall(r'^import (\w+)', source, re.M)) & files.keys()))
    graph.prepare()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])))
        env.setdefault('LEAN_NUM_THREADS', '2')

        def build(name):
            subprocess.run([lean, '-DwarningAsError=true', '-o', f'{tmp}/{name}.olean',
                            name + '.lean'], env=env, cwd=src, check=True)
            print('PASS', name, flush=True)
            return name

        with ThreadPoolExecutor(max_workers=int(os.getenv('ACCEPT_JOBS', '3'))) as pool:
            while graph.is_active():
                ready = graph.get_ready()
                graph.done(*list(pool.map(build, ready)))
        audit = Path(tmp) / 'CheckSupplements.lean'
        audit.write_text('import Lean\n' + ''.join(f'import {n}\n' for n in sorted(files)) +
                         'open Lean in\nrun_cmd do\n  let mods : List Name := [' +
                         ', '.join('`' + n for n in sorted(files)) + ']\n' + """
  let env ← getEnv
  let mut loaded := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains mod then
      loaded := loaded + 1
      for ci in data.constants do
        if ci.isAxiom then throwError "Local axiom {ci.name}"
        if ci.isTheorem then
          proofs := proofs + 1
          for ax in ← collectAxioms ci.name do
            unless [`propext, `Quot.sound, `Classical.choice].contains ax do
              throwError "Unexpected axiom {ax} in {ci.name}"
  unless loaded == mods.length do throwError "Missing modules"
  logInfo m!"PASS {loaded} modules, {proofs} theorems including generated declarations"
""")
        subprocess.run([lean, '-DwarningAsError=true', audit.name], env=env, cwd=tmp, check=True)


paper2 = root / 'PaperII/lean'
modules = {p.stem: p for p in paper2.glob('*.lean')}
subprocess.run(['sha256sum', '--quiet', '-c', 'PaperII/sources.sha256'], check=True)
if sorted(str(p.relative_to(root)) for p in modules.values()) != sorted(
        line.split()[1] for line in (root / 'PaperII/sources.sha256').read_text().splitlines()):
    raise SystemExit('Paper II inventory mismatch')
verify_group(paper2, modules)
verify_group(src, files)
