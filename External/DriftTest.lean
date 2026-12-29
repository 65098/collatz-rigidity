import GuardArmDrift

namespace DriftTest
open GateTest CrossScale Clock24 ChargeLanding AdjacentSmall

def Late (x d : ℕ) := 9*d ≤ 152*gap x d

instance (x d : ℕ) : Decidable (Late x d) := by
  unfold Late
  infer_instance

theorem late {x : ℕ} (p : 0<x) (q : diff x) : ∃ D, ∀ d≥D, Late x d := by
  have l := Nat.log2_self_le (show x ≠ 0 by omega)
  have u := Nat.lt_log2_self (n:=x)
  by_cases a : Converges x
  · have b : ¬Converges (x+1) := fun e => q (iff_of_true a e)
    obtain ⟨n,e⟩ := a
    refine ⟨2*n,fun d hd => ?_⟩
    have t := GuardArmDrift.drift (y:=x+1) l u (Nat.succ_pos _) b e (d-n)
    rw [Nat.add_sub_of_le (by omega : n≤d)] at t
    unfold Late gap
    omega
  · have b : Converges (x+1) := by
      by_contra f
      exact q (iff_of_false a f)
    obtain ⟨n,e⟩ := b
    refine ⟨2*n,fun d hd => ?_⟩
    have t := GuardArmDrift.drift (x:=x+1) (l.trans (Nat.le_succ x)) u.le p a e (d-n)
    rw [Nat.add_sub_of_le (by omega : n≤d)] at t
    unfold Late gap
    omega

private theorem cycle (d : ℕ) : d ≤ 2*odds 1 d := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d a _ =>
    rw [show d+2=2+d by omega,splitOdds,show run 1 2=1 by rfl,show odds 1 2=1 by rfl]
    omega

private theorem bounds {x n : ℕ} (e : run x n=1) {d : ℕ} (l : n≤d) :
    d ≤ 2*odds x d+n ∧ 2*odds x d ≤ d+2*odds x n+1 := by
  have u := splitOdds x n (d-n)
  rw [Nat.add_sub_of_le l,e] at u
  have := GuardArmDrift.tail (d-n)
  have := cycle (d-n)
  omega

theorem early {x : ℕ} (p : Converges x) (q : Converges (x+1)) :
    ∃ D, ∀ d≥D, ¬Late x d := by
  obtain ⟨n,e⟩ := p
  obtain ⟨m,f⟩ := q
  refine ⟨152*(n+m+odds x n+odds (x+1) m+1),fun d l => ?_⟩
  have a := bounds e (by omega : n≤d)
  have b := bounds f (by omega : m≤d)
  unfold Late gap
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DriftTest.late, #[`GuardArmDrift.drift]),
      (``bounds, #[`ChargeLanding.splitOdds, `GuardArmDrift.tail]),
      (`DriftTest.early, #[``bounds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DriftTest
