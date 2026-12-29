import Lean
import CollatzResearch

open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  let mut state : CollectAxioms.State := {}
  let mut rows := #[]
  let mut names := #[]
  let mut generated := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if ![`Init,`Std,`Lean,`Lake].contains mod.getRoot then
      names := names.push mod.toString
      modules := modules + 1
      for ci in data.constants do
        if ci.isAxiom then throwError "Local axiom {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          -- Lean 4.19 code generator helpers, never exempt a theorem.
          let tail := ci.name.toString.splitOn "." |>.getLast!
          unless !ci.isTheorem && ["_cstage1","_cstage2","_unsafe_rec"].contains tail do
            throwError "Unexpected unsafe or partial declaration {ci.name}"
          generated := generated + 1
          continue
        if ci.isTheorem then count := count + 1
        state := ((CollectAxioms.collect ci.name).run env |>.run state).2
        let deps := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
        let mut refs := #[]
        for dep in deps do
          if let some idx := env.getModuleIdxFor? dep then
            let owner := env.header.moduleNames[idx.toNat]!
            if ![`Init,`Std,`Lean,`Lake].contains owner.getRoot then
              refs := refs.push dep.toString
        let kind := if ci.isTheorem then "T" else "D"
        let mut binders := "-"
        if ci.isTheorem && !ci.name.isInternal then
          let n ← Elab.Command.liftTermElabM do
            Meta.forallTelescope ci.type fun xs _ => do
              let mut n := 0
              for x in xs do
                if ← Meta.isProp (← Meta.inferType x) then n := n + 1
              return n
          binders := toString n
        rows := rows.push (String.intercalate "\t" ([mod.toString,ci.name.toString,kind,binders] ++ refs.toList))
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  IO.FS.createDirAll ".lake/audit"
  IO.FS.writeFile ".lake/audit/modules.txt" (String.intercalate "\n" names.toList ++ "\n")
  IO.FS.writeFile ".lake/audit/declarations.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Audited {rows.size} declarations, {count} theorems (including generated proofs) in {modules} modules. Excluded {generated} compiler helpers. Axioms: {state.axioms}"
