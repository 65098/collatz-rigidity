import IslandPortRatioFutureJoint
namespace ForestStableRate
open ForestGateFamily

theorem budget {n t : ℕ} (a : 2^128≤n) (b : 100*t≤99*height n) :
    t * 2^((2080*t+2*height n)/10000+84) <
      2^(2013*height n/10000)*(StripPreSpan.tol n+1) := by
  have size : 1000000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : t≤2^((n+1)*6) := by
    rw [pow_mul]
    apply le_trans (show t≤height n by omega)
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self (StripPreSpan.tol n)) (Nat.two_pow_pos _))
  unfold StripPreSpan.tol StripPreSpan.g
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestStableRate.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPreSpan.tol,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestStableRate
