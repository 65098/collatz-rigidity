"""Fetch exact source inputs. No unverified archive is unpacked or executed."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import zipfile

here = Path(__file__).resolve().parent
pins = {line.split()[1]:line.split()[0] for line in (here/'archives.sha256').read_text().splitlines()}
def verify(name):
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != pins[name]:
        raise SystemExit(f'Unexpected SHA-256 for {name}')
def fetch(name,url):
    if not Path(name).exists():
        tmp=Path(name+'.part')
        subprocess.run(['curl','--proto','=https','--proto-redir','=https','-fsSL','--retry','3',url,'-o',tmp],check=True)
        if hashlib.sha256(tmp.read_bytes()).hexdigest()!=pins[name]:
            raise SystemExit(f'Unexpected SHA-256 for {name}')
        tmp.replace(name)
    verify(name)

def package(p):
    name=p['name']
    filename=name+'.tgz'
    repo=p['url'].removeprefix('https://github.com/')
    fetch(filename,f'https://codeload.github.com/{repo}/tar.gz/{p["rev"]}')
    path=Path('deps')/name
    path.mkdir(parents=True,exist_ok=True)
    subprocess.run(['tar','xzf',filename,'-C',path,'--strip-components=1'],check=True)

papers='https://www.proofatlas.ai/papers/'
u='positive-density-log-time-collatz'
v='positive-lower-density-collatz-predecessors'
fetch('base.zip', f'{papers}{u}/{u}-v2.1-source.zip')
fetch('ext.zip', f'{papers}{v}/{v}-v1.1-source.zip')
with zipfile.ZipFile('ext.zip') as archive:
    archive.extractall()
extension=Path('collatz-predecessor-density')
if not Path('upstream').exists():
    subprocess.run([sys.executable,extension/'scripts/assemble.py','--baseline-zip','base.zip','--output','upstream'],check=True)
# Verify the pinned files, not just the existence of a previous build directory.
with zipfile.ZipFile('ext.zip') as archive:
    if Path('upstream/scripts/verify-assembly.py').read_bytes()!=archive.read(str(extension/'scripts/verify-assembly.py')):
        raise SystemExit('Unexpected assembly checker')
verify('upstream/assembly.json')
with ThreadPoolExecutor(5) as pool:
    list(pool.map(package,json.loads((extension/'lake-manifest.json').read_text())['packages']))
