#!/usr/bin/env python3
"""Rebuild External dependents on top of a previously verified full build.

From the project root (Python 3.11+):
  python3 scripts/recheck_dependents.py FuseChain --plan
  python3 scripts/recheck_dependents.py FuseChain --overlay /tmp/my-objects --only GridRate

Without --overlay, recompile the named roots too. The trusted overlay goes
ahead of the baseline on LEAN_PATH. Name every changed module as a root.
--only limits verification to the indicated dependents and the affected
imports needed for them. All generated objects and logs stay in a new
directory. For a clean full build use bash External/verify.sh instead.
"""
import argparse
import concurrent.futures as cf
import graphlib
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "External"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SRC))
import audit_all


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("roots", nargs="*", help="External module names without .lean")
    parser.add_argument("--overlay", type=Path, help="Trusted directory with recompiled roots")
    parser.add_argument("--only", action="append", help="Stop at this dependent (repeatable)")
    parser.add_argument("--output", type=Path, help="New or empty directory for the run")
    parser.add_argument("--work", type=Path, default=os.getenv("DENSITY_WORK", ROOT / ".lake/density"))
    parser.add_argument("--jobs", type=int, default=4, help="Maximum parallel Lean processes")
    parser.add_argument("--threads", type=int, default=2, help="Threads per Lean process")
    parser.add_argument("--plan", action="store_true", help="Print the selected rebuild order and exit")
    parser.add_argument("--all", action="store_true", help="Build every External file without a baseline bridge")
    args = parser.parse_args()
    if args.all and (args.roots or args.overlay or args.only):
        parser.error("--all requires an independent build")
    if not args.all and not args.roots:
        parser.error("Specify roots or --all")
    if min(args.jobs, args.threads) < 1:
        parser.error("jobs and threads must be positive")
    libraries = set(audit_all.modules(SRC))
    roots = set(args.roots)
    if roots - libraries:
        parser.error("Unknown library module(s): " + str(sorted(roots - libraries)))
    files = {p.stem: p for p in sorted(SRC.glob("*.lean"))}
    fingerprints = {m: digest(p) for m, p in files.items()}
    schedule = digest(SRC / "verify.sh")
    deps = {}
    for m, path in files.items():
        # External uses one import per line. Reject unexpected syntax
        # rather than silently losing an edge of the dependency graph.
        names = re.findall(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import\b(.*)$",
                           path.read_text(), re.M)
        names = {name.partition("--")[0].strip() for name in names}
        if any(not re.fullmatch(r"[\w.]+", name) for name in names):
            parser.error(f"Unsupported import syntax in {path}")
        deps[m] = names & libraries
    order = list(graphlib.TopologicalSorter(deps).static_order())
    affected = set(files) if args.all else roots.copy()
    for m in order:
        if deps[m] & affected:
            affected.add(m)
    if args.only:
        chosen = set(args.only)
        if chosen - affected:
            parser.error("Not in dependency cone: " + str(sorted(chosen - affected)))
        for m in reversed(order):
            if m in chosen:
                chosen.update(deps[m] & affected)
        affected = chosen
    targets = affected - roots if args.overlay else affected
    if args.plan:
        for m in order:
            if m in targets:
                print(m)
        return
    work = args.work.resolve()
    env = dict(os.environ, ELAN_TOOLCHAIN=(SRC / "lean-toolchain").read_text().strip())
    env.pop("LEAN_SRC_PATH", None)
    if env.get("DENSITY_LEAN_BIN"):
        env["PATH"] = str(Path(env["DENSITY_LEAN_BIN"]).resolve()) + os.pathsep + env["PATH"]
    version = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    if "version 4.30.0-rc2," not in version or "3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc" not in version:
        parser.error("Expected the pinned External compiler, got " + version)
    paths = []
    overlay_hashes = {}
    if args.overlay:
        overlay = args.overlay.resolve()
        for m in roots:
            obj = overlay / (m + ".olean")
            if not obj.is_file():
                parser.error(f"Missing {obj}")
            overlay_hashes[obj] = digest(obj)
        paths.append(overlay)
    if not args.all:
        paths.append(work / "bridge")
    paths.extend([work / "upstream/.lake/build/lib/lean", work / "local"])
    paths.extend(sorted((work / "deps").glob("*/.lake/build/lib/lean")))
    if not all(p.is_dir() for p in paths):
        parser.error("Run External/verify.sh first or point --work to a verified build")
    stage = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="collatz-recheck-"))
    stage.mkdir(parents=True, exist_ok=True)
    if any(stage.iterdir()):
        parser.error("--output must be empty")
    out = stage / "bridge"
    out.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *paths]))
    start = time.monotonic()
    print(f"{version}\nOutput: {stage}\nRecompiling {len(targets)} files", flush=True)

    def compile_one(m):
        cmd = ["lean", f"-j{args.threads}"]
        if m in libraries:
            cmd.extend(["-o", out / (m + ".olean")])
        log = stage / (m + ".log")
        with log.open("w") as stream:
            result = subprocess.run([*cmd, files[m].name], cwd=SRC, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode or "sorryAx" in log.read_text():
            raise RuntimeError(f"{m} failed, see {log}\n{log.read_text()[-1500:]}")
        return m

    queue = graphlib.TopologicalSorter({m: deps[m] & targets for m in order if m in targets})
    queue.prepare()
    running = set()
    count = 0
    ready = []
    with cf.ThreadPoolExecutor(args.jobs) as pool, (stage / "checked.tsv").open("w") as log:
        while queue.is_active():
            ready.extend(queue.get_ready())
            while ready and len(running) < args.jobs:
                running.add(pool.submit(compile_one, ready.pop()))
            done, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
            for task in done:
                m = task.result()
                queue.done(m)
                count += 1
                print(m, fingerprints[m], sep="\t", file=log, flush=True)
                if count % 25 == 0 or count == len(targets):
                    print(f"{count}/{len(targets)} at {time.monotonic()-start:.1f}s", flush=True)
    if count != len(targets):
        raise SystemExit("Incomplete build")
    # The proof audit only covers the affected libraries, including overlay roots.
    names = [m for m in order if m in affected and m in libraries]
    probe = stage / "RecheckAudit.lean"
    probe.write_text(audit_all.audit(names))
    subprocess.run(["lean", str(probe)], env=env, cwd=SRC, check=True)
    if (digest(SRC / "verify.sh") != schedule or
            {p.stem: digest(p) for p in SRC.glob("*.lean")} != fingerprints or
            any(digest(p) != h for p, h in overlay_hashes.items())):
        raise SystemExit("Inputs changed during verification, please rerun")
    print(f"Checked {len(names)} library modules in {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main()

