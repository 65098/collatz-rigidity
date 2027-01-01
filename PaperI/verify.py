#!/usr/bin/env python3
"""Check Paper I against prepared dependencies."""
from concurrent.futures import ThreadPoolExecutor
import graphlib
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXT = ROOT / "External"
sys.dont_write_bytecode = True
sys.path.insert(0, str(EXT))
import audit_all


def sources():
    files = [*sorted(EXT.glob("TreeSidon*.lean")), *sorted((HERE / "lean").glob("*.lean"))]
    if not files or not any(p.parent == HERE / "lean" for p in files):
        raise SystemExit("No Paper I sources")
    if len(set(f.stem for f in files)) != len(files):
        raise SystemExit("Duplicate module names")
    return {p.stem: p for p in files}


def inputs():
    return {m: hashlib.sha256(p.read_bytes()).hexdigest() for m, p in sources().items()}


def main():
    work = (EXT / (os.getenv("DENSITY_WORK") or "../.lake/density")).resolve()
    dirs = [work/"bridge", work/"upstream/.lake/build/lib/lean", work/"local",
            *sorted(work.glob("deps/*/.lake/build/lib/lean"))]
    if os.getenv("PAPER_USE_BRIDGE") == "1":
        dirs[2] = ROOT / ".lake/build/lib/lean"
    if not all(p.is_dir() for p in dirs):
        raise SystemExit("Build External using bash External/verify.sh first.")
    env = dict(os.environ, ELAN_TOOLCHAIN=(EXT/"lean-toolchain").read_text().strip())
    env.pop("LEAN_SRC_PATH", None)
    lean = str(Path(env["DENSITY_LEAN_BIN"]).resolve()/"lean") if env.get("DENSITY_LEAN_BIN") else "lean"
    version = subprocess.check_output([lean, "--version"], text=True, env=env).strip()
    if "4.30.0-rc2," not in version or "3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc" not in version:
        raise SystemExit("Unexpected toolchain: " + version)
    base = ROOT/".lake/paper1"
    base.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(dir=base, prefix="build-"))
    print(version, stage, sep="\n", flush=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [stage, *dirs]))
    files, hashes = sources(), inputs()
    deps = {}
    for name, path in files.items():
        if re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b", path.read_text()):
            raise SystemExit(f"Review forbidden token in {path}")
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import[ \t]+([\w.]+)", path.read_text())
        deps[name] = set(imports) & files.keys()
    order = list(graphlib.TopologicalSorter(deps).static_order())
    def compile_module(name):
        source = files[name]
        if source.parent == EXT and os.getenv("PAPER_USE_BRIDGE") == "1":
            if not (work / "bridge" / (name + ".olean")).is_file():
                raise SystemExit("Missing " + name)
            return
        print(name, flush=True)
        cmd = [lean, "-j2", "-DwarningAsError=true", "-o", str(stage/(name+".olean")), source.name]
        subprocess.run(cmd, cwd=source.parent, env=env, check=True)
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    with ThreadPoolExecutor(max_workers=int(os.getenv("JOBS", "3"))) as pool:
        while graph.is_active():
            ready = graph.get_ready()
            list(pool.map(compile_module, ready))
            graph.done(*ready)
    probe = stage/"Audit.lean"
    probe.write_text(audit_all.audit(order).replace("External audit", "Paper I audit"))
    subprocess.run([lean, "-DwarningAsError=true", str(probe)], cwd=stage, env=env, check=True)
    subprocess.run(['python3', str(ROOT / 'scripts/proof_graph.py'), 'PaperI', lean],
                   cwd=ROOT, env=env, check=True)
    if inputs() != hashes:
        raise SystemExit("Sources changed during build. Run again.")
    (stage/"sources.sha256").write_text("".join(
        f"{hashes[m]}  {files[m].relative_to(ROOT)}\n" for m in sorted(order)))
    expected = (HERE/"sources.sha256").read_text().splitlines()
    actual = (stage/"sources.sha256").read_text().splitlines()
    if sorted(expected) != sorted(actual):
        raise SystemExit("Paper I source inventory or digest mismatch")
    print("Verified objects and source hashes:", stage)


if __name__ == "__main__":
    main()
