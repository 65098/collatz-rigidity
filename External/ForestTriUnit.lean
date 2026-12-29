import ForestTreeJoint

namespace ForestTriUnit
open Clock24 CrossScale

theorem unit {x t:ℕ} (P:0<odds x t) : run x t%3≠0 := FloorRoot.unitAfter P

def forbidden (d j v:ℕ) := (run v d+3^j*((3-v%3)*2^d%3))%3^(j+1)

theorem avoid {x t i j b:ℕ} (E:run x t=b) (I:i≤t) (O:0<odds x i)
    (J:odds (run x i) (t-i)=j) :
    b%3^(j+1)≠forbidden (t-i) j (run x i%2^(t-i)) := by
  let y := run x i
  let d := t-i
  let v := y%2^d
  let q := y/2^d
  have g : v+2^d*q=y := Nat.mod_add_div .. 
  have w := DeepFork.shadow v q d
  have e : run y d=b := by unfold y d;rw [←shifted,Nat.add_sub_of_le I,E]
  rw [g,e,show odds y d=j from J] at w
  intro N
  change b%3^(j+1)=forbidden d j v at N
  unfold forbidden at N
  rw [w.2,←w.1,pow_succ] at N
  have m : Nat.ModEq 3 q ((3-v%3)*2^d%3) :=
    Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^j≠0) (Nat.ModEq.add_left_cancel' _ N)
  have inv : Nat.ModEq 3 (2^d*2^d) 1 := by
    rw [←mul_pow]
    simpa only [one_pow] using (show Nat.ModEq 3 (2*2) 1 by decide).pow d
  have a := (m.trans (show Nat.ModEq 3 ((3-v%3)*2^d%3) ((3-v%3)*2^d) from Nat.mod_mod ..)).mul_right (2^d)
  rw [mul_assoc] at a
  have r := (a.trans (inv.mul_left (3-v%3))).add_left v
  rw [mul_comm q,g,mul_one] at r
  have u : y%3≠0 := unit O
  unfold Nat.ModEq at r
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriUnit.unit, #[`FloorRoot.unitAfter]),
      (`ForestTriUnit.avoid, #[`ForestTriUnit.unit,`DeepFork.shadow,`Nat.ModEq.mul_left_cancel'])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriUnit
