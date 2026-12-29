import ForestTriUnit
import ForestTriLift

namespace ForestTriEscape
open Clock24 CrossScale ForestTriUnit ForestTriTreeWeight

theorem escape {W:Finset ℕ} {f X:ℕ→ℕ} {q j z t p:ℕ} (Q:q∈W)
    (H:full (W.image f) j (f q)) (A:∀ w∈W,run (X w) t=f w+z ∧ odds (X w) t=p)
    (i:ℕ) (I:i≤t) (O:0<odds (X q) i) (J:odds (run (X q) i) (t-i)=j) :
    ∃ w∈W,(f w+z)%3^(j+1)=forbidden (t-i) j (run (X q) i%2^(t-i)) ∧
      f w%3^j=f q%3^j ∧ f w%3^(j+1)≠f q%3^(j+1) ∧
      run (X w) i%2^(t-i)≠run (X q) i%2^(t-i) := by
  let y := run (X q) i
  let d := t-i
  let v := y%2^d
  let b := run v d+3^j*((3-v%3)*2^d%3)
  have eq : run y d=f q+z := by unfold y d;rw [←shifted,Nat.add_sub_of_le I,(A q Q).1]
  have sh := DeepFork.shadow (y%2^d) (y/2^d) d
  rw [Nat.mod_add_div,eq,show odds y d=j from J] at sh
  have low : b%3^j=(f q+z)%3^j := by
    unfold b v
    rw [sh.2,←sh.1,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  obtain ⟨w,U,E⟩ := ForestTriLift.target H low
  have s : Nat.ModEq (3^j) (f w+z) b :=
    (show Nat.ModEq (3^(j+1)) (f w+z) b from E).of_dvd (pow_dvd_pow 3 (Nat.le_succ j))
  refine ⟨w,U,E,Nat.ModEq.add_right_cancel' z (s.trans low),?_,?_⟩
  · intro g
    have a := (show Nat.ModEq (3^(j+1)) (f w) (f q) from g).add_right z
    exact avoid (A q Q).1 I O J (a.symm.trans E)
  intro g
  have a := (ForestMixedPrefix.prefix g (t-i) le_rfl).1.trans J
  have l := ChargeLanding.splitOdds (X w) i (t-i)
  have r := ChargeLanding.splitOdds (X q) i (t-i)
  rw [Nat.add_sub_of_le I,(A w U).2,a] at l
  rw [Nat.add_sub_of_le I,(A q Q).2,J] at r
  have m := avoid (A w U).1 I (by omega) a
  rw [g] at m
  exact m E

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriEscape.escape, #[`ForestTriLift.target,`ForestTriUnit.avoid,`DeepFork.shadow,
      `ForestMixedPrefix.prefix,`ChargeLanding.splitOdds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriEscape
