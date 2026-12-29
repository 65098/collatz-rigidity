import ForestPairRead

namespace ForestPhaseLift
open CrossScale Clock24 FloorVisits

def phase (r p x : ℕ) := 3^(p-odds x r)*run (x%2^r) r

theorem lift {u p a x z r : ℕ} (L : Landing (2^a) x z u) (P : odds x u=p) (R : r≤u) :
    ∃ e : ℕ, 3^(p-odds x r)-2^(p-odds x r)≤e ∧ 3*e≤2^(u-r)*(p-odds x r) ∧
    2^(u-r)*z=phase r p x+3^p*(x/2^r)+e := by
  obtain ⟨v,h⟩ := FloorVisits.label (r:=0) L R
  rw [P] at h
  have k : odds x r ≤ p := by omega
  have eq : odds (run x r) (u-r)=p-odds x r := by omega
  have lo := ForestPairLine.lower v eq
  have hi := ForestPairLine.line v eq
  refine ⟨2^(u-r)*z-3^(p-odds x r)*run x r, by omega, by omega, ?_⟩
  have sh := DeepFork.shadow (x%2^r) (x/2^r) r
  rw [Nat.mod_add_div] at sh
  have base : 3^(p-odds x r)*run x r=phase r p x+3^p*(x/2^r) := by
    rw [phase,sh.2,←sh.1,mul_add,←mul_assoc,←pow_add,Nat.sub_add_cancel k]
  rw [←base]
  omega

theorem phase_congr {r p x y : ℕ} (h : x%2^r=y%2^r) : phase r p x=phase r p y := by
  rw [phase,phase,(ForestMixedPrefix.prefix h r le_rfl).1,h]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseLift.lift,#[`FloorVisits.label,`ForestPairLine.lower,`ForestPairLine.line,`DeepFork.shadow]),
      (`ForestPhaseLift.phase_congr,#[`ForestMixedPrefix.prefix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseLift
