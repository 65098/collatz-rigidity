"""Structural screens on elaborated core and External theorem types. Run after both builds."""
from pathlib import Path
import os, sys, subprocess
root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"External"))
sys.dont_write_bytecode=True
import audit_all
code=r"""
open Lean Meta
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd do
  let env ← getEnv
  let targets := ((env.header.imports.map (·.module)).filter (· != `Lean)).foldl (fun s n => s.insert n) ({} : NameHashSet)
  let mut neg : Std.HashMap Expr Name := {}
  let mut thms := #[]
  let mut mods := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless targets.contains m do continue
    mods := mods + 1
    for c in md.constants do
      unless c.isTheorem do continue
      thms := thms.push (m,c)
      let ty := c.type.consumeMData
      if ty.isAppOfArity `Not 1 then
        neg := neg.insert ty.appArg! c.name
      if ty.isForall && ty.bindingBody!.isConstOf `False then
        neg := neg.insert ty.bindingDomain! c.name
  unless mods = targets.size do throwError "missing modules"
  for n in [`SemanticProbe.numeric, `SemanticProbe.direct, `SemanticProbe.square] do
    if let some c := env.find? n then thms := thms.push (`SemanticProbe,c)
  let named := neg.toList.filter (fun a => !a.2.isInternal)
  let mut rows := #[]
  for (m,c) in thms do
    let line ← Elab.Command.liftTermElabM do
      forallTelescope c.type fun xs result => do
        let mut hyps := #[]
        let mut facts := #[]
        let mut flags : Array String := #[]
        for x in xs do
          let p := (← inferType x).consumeMData
          unless ← isProp p do continue
          if p.isConstOf `False then flags := flags.push "False"
          if p.isConstOf `True then flags := flags.push "True"
          if p == result then flags := flags.push "conclusion-as-input"
          if let some n := neg[p]? then flags := flags.push s!"refuted:{n}"
          if !p.hasFVar && !c.name.isInternal && !result.isConstOf ``False then
            for (other, name) in named do
              if p != other then
                if ← withReducible <| isDefEq p other then
                  flags := flags.push s!"refuted:{name}"
          for q in hyps do
            if mkNot p == q || mkNot q == p then flags := flags.push "opposite"
            if p == q then flags := flags.push "repeated"
          hyps := hyps.push p
          facts := facts.push x
        if !facts.isEmpty && !c.name.isInternal && !result.isConstOf ``False then
          let inconsistent ← withoutModifyingState do
            let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
            try
              Lean.Elab.Tactic.Omega.omega facts.toList goal.mvarId!
              return true
            catch _ => return false
          flags := flags.push (if inconsistent then "omega-conflict" else "omega-unresolved")
        if result.isConstOf `False then flags := flags.push "contradiction-lemma"
        return s!"{m}\t{c.name}\t{hyps.size}\t{String.intercalate "," flags.toList}"
    rows := rows.push line
  IO.FS.writeFile "OUTFILE" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Screened {rows.size} theorems including controls in {mods} modules"
"""
def run(kind, names, paths, version, binary):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in paths),
               ELAN_TOOLCHAIN=version.read_text().strip())
    output = root/".lake"/"audit"/(kind+"-semantics.tsv")
    output.parent.mkdir(parents=True,exist_ok=True)
    tests = r"""
namespace SemanticProbe
theorem numeric (n : Nat) (_ : n < 5) (_ : 8 ≤ n) : 2 = (2:Nat) := rfl
theorem direct (p : Prop) (_ : p) (_ : ¬p) : 2 = (2:Nat) := rfl
"""
    if kind=="external":
        tests += r"""
theorem square (_ : ∀ c L : ℕ, ∃ n > L,
  2 * DensitySquare.D c * PortResidualRim.baseBill c (n*n) (2*(n*n)) ≤ n*3^(2*(n*n))) :
  2 = (2:Nat) := rfl
"""
    tests += "end SemanticProbe\n"
    inp = "prelude\nimport Lean\n"+"".join(f"import {n}\n" for n in names)+tests+code.replace("OUTFILE",str(output.relative_to(root)))
    subprocess.run([binary,"--stdin"],input=inp,text=True,cwd=root,env=env,check=True)
    lines = output.read_text().splitlines()
    probes = {r.split("\t")[1]:r for r in lines if r.startswith("SemanticProbe\t")}
    expected={"numeric":"omega-conflict","direct":"opposite"}
    if kind=="external":
        expected["square"]="refuted:DensityFloor.square_obstruction"
    for name,flag in expected.items():
        if flag not in probes["SemanticProbe."+name]:
            raise SystemExit(f"Self-test failed: {name}")
    rows=[r for r in lines if not r.startswith("SemanticProbe\t")]
    output.write_text("\n".join(rows)+"\n")
    print(kind,len(rows),"project theorems;",len(probes),"controls passed",flush=True)
    flagged=[]
    for row in rows:
        flags=row.split("\t")[-1]
        if "contradiction-lemma" not in flags and any(k in flags for k in ("opposite","refuted:","False","omega-conflict","conclusion-as-input")):
            print("REVIEW",row,flush=True)
            flagged.append(row)
    return len(flagged)
core=(root/"CollatzResearch.lean").read_text().splitlines()
issues=run("core",[line.split()[1] for line in core if line.startswith("import ")]+["CollatzResearch"],
    [root/".lake/build/lib/lean"],root/"lean-toolchain",os.getenv("CORE_LEAN","lean"))
work=(root/"External"/(os.getenv("DENSITY_WORK") or "../.lake/density")).resolve()
issues+=run("external",audit_all.modules(root/"External"),[work/"bridge",work/"upstream/.lake/build/lib/lean",work/"local",*sorted(work.glob("deps/*/.lake/build/lib/lean"))],root/"External/lean-toolchain",str(Path(os.environ["DENSITY_LEAN_BIN"]).resolve()/"lean") if os.getenv("DENSITY_LEAN_BIN") else "lean")


if issues:
    raise SystemExit(f"{issues} candidates require review, see .lake/audit/*-semantics.tsv")
