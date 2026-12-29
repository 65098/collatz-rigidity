"""Compile the authenticated ProofAtlas closure with bounded concurrent Lean jobs."""
import json, os, sys, subprocess, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

root = Path(sys.argv[1]).resolve()
os.chdir(root)
version = subprocess.check_output(['lean','--version'], text=True).strip()
if 'version 4.30.0-rc2,' not in version:
    sys.exit(version)
subprocess.run([sys.executable, 'scripts/verify-assembly.py'], check=True)
manifest = json.loads(Path('assembly.json').read_text())
files = {r['module']:r for r in manifest['files'] if 'module' in r}
deps = {k:set(r['imports']) & files.keys() for k,r in files.items()}
out = Path('.lake/build/lib/lean').resolve()
logs = Path('.lake/replay')
logs.mkdir(exist_ok=True,parents=True)
env = dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
def compile_one(m):
    src=Path(files[m]['path'])
    obj=out/src.with_suffix('.olean')
    obj.parent.mkdir(exist_ok=True,parents=True)
    log=logs/(m+'.log')
    stamp=logs/(m+'.stamp')
    stamp.unlink(missing_ok=True)
    cmd=['lean','--threads=1','--tstack=65536','-DrelaxedAutoImplicit=false',
         '-DautoImplicit=false','-Dpp.unicode.fun=true','-o',str(obj),str(src)]
    with log.open('wb') as f:
        p=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT)
    data=log.read_text()
    if p.returncode or 'sorryAx' in data or 'declaration uses' in data and 'sorry' in data:
        raise RuntimeError(f'{m} code {p.returncode}: {data[:1500]}')
    stamp.write_text(files[m]['sha256'])
def ready(m):
    stamp=logs/(m+'.stamp')
    return (stamp.is_file() and stamp.read_text()==files[m]['sha256'] and
            (out/Path(files[m]['path']).with_suffix('.olean')).is_file())
# A build is resumed only inside an already verified, version-pinned working tree.
done={m for m in files if ready(m)} if '--resume' in sys.argv else set()
pending=files.keys()-done
jobs=int(os.getenv('JOBS','6'))
running={}
print(version, 'resumed',len(done),flush=True)
with ThreadPoolExecutor(jobs) as pool:
    while pending or running:
        for m in sorted(k for k in pending if deps[k]<=done)[:jobs-len(running)]:
            pending.remove(m)
            running[pool.submit(compile_one,m)]=m
        if not running: sys.exit('Cyclic source dependencies')
        for future in wait(running,return_when=FIRST_COMPLETED)[0]:
            m=running.pop(future)
            future.result()
            done.add(m)
            print(time.strftime('%H:%M:%S'), len(done),m,flush=True)
