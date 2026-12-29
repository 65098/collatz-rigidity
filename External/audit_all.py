"""Audit every declaration from the scheduled External modules after compilation."""

from pathlib import Path
import re
import subprocess
import tempfile


def modules(root: Path) -> list[str]:
    steps = (root / "verify.sh").read_text().splitlines()
    built = []
    seen = set()
    checks = {"Check", "FloorCheck", "CorridorAudit"}
    for step in steps:
        if not step.startswith("lean "):
            continue
        m = re.fullmatch(r'lean (?:-o "\$work/bridge/(\w+)\.olean" )?(\w+)\.lean', step)
        if not m:
            raise SystemExit(f"Unrecognised build step: {step}")
        output, name = m.groups()
        expected = None if name in checks else name
        if name in seen or output != expected:
            raise SystemExit(f"Invalid build step: {step}")
        seen.add(name)
        if output:
            built.append(name)
    files = {p.stem for p in root.glob("*.lean")}
    if files != seen or not built or not checks <= seen:
        raise SystemExit(f"External inventory mismatch: {sorted((files ^ seen) | (checks - seen))}")
    return built


def audit(names: list[str]) -> str:
    imports = "prelude\n" + "".join(f"import {name}\n" for name in names)
    return imports + """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let targets := (env.header.imports.map (·.module)).foldl
    (fun s n => s.insert n) ({} : NameHashSet)
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless targets.contains m do continue
    modules := modules + 1
    for c in md.constants do
      if c.isUnsafe then throwError "Unsafe declaration in {m}: {c.name}"
      declarations := declarations + 1
      if c.isTheorem then theorems := theorems + 1
      let axs ← collectAxioms c.name
      unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
        throwError "Unexpected axioms in {m}.{c.name}: {axs}"
  unless modules = COUNT do throwError "Expected COUNT modules, checked {modules}"
  logInfo m!"External audit passed for {modules} modules, {declarations} declarations, {theorems} theorems"
""".replace("COUNT", str(len(names)))


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="collatz-audit-") as stage:
        probe = Path(stage) / "ExternalAudit.lean"
        probe.write_text(audit(modules(root)))
        subprocess.run(["lean", str(probe)], check=True)

