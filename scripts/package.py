"""Export the project, manuscript and reviews. Preserve source bytes and third party notices."""
import gzip, io, os, re, subprocess, tarfile
from pathlib import Path
from hashlib import sha256
root = Path(__file__).resolve().parents[1]
os.chdir(root)
out = Path("dist/CollatzResearch.tar.gz")
out.parent.mkdir(exist_ok=True)
files = {}
tracked = None
if Path(".git").exists():
    tracked = set(subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0"))
for folder, dirs, names in os.walk("."):
    dirs[:] = sorted(d for d in dirs if d not in {".lake",".git",".build","__pycache__","dist"})
    for name in names:
        f = Path(folder,name)
        if tracked is not None and f.as_posix() not in tracked:
            continue
        if f.is_symlink() or (f.suffix not in {".cff",".bib",".lean",".py",".sh",".md",".toml",".json",".sha256",".yml",".yaml",".tsv",".tex",".pdf"} and name not in {
            ".gitignore",".gitattributes","lean-toolchain","LICENSE","NOTICE","BASELINE_LICENSE","BASELINE_NOTICE"}):
            raise SystemExit(f"Review unexpected file: {f}")
        data = f.read_bytes()
        if f.suffix == ".md":
            def link(m):
                label,target = m.groups()
                if "." not in target and "/" not in target: return m[0]
                if target.startswith(("https:", "http:", "#", "mailto:")):
                    return m[0]
                p = (f.parent / target.split("#")[0]).resolve()
                if not p.is_relative_to(root):
                    return label+"（工作区笔记 "+p.name+"）"
                if not p.exists():
                    raise SystemExit(f"Broken link {f}: {target}")
                return m[0]
            data = re.sub(r'\[([^\[\]\n]+)\]\(([^)\n]+)\)',link,data.decode()).encode()
        files[f] = data
with gzip.GzipFile(out,"wb",mtime=0) as stream, tarfile.open(fileobj=stream,mode="w") as tar:
    for f,data in sorted(files.items()):
        entry = tarfile.TarInfo("CollatzResearch/"+str(f))
        entry.size = len(data)
        entry.mode = 0o755 if f.suffix == ".sh" else 0o644
        tar.addfile(entry,io.BytesIO(data))
out.with_suffix(".gz.sha256").write_text(sha256(out.read_bytes()).hexdigest()+"  "+out.name+"\n")
print(out,len(files),"files")
