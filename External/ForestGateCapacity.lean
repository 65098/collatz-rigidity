import ForestGateFamily
import IslandPortPostFork

namespace ForestGateCapacity
open ForestGateFamily StripGateClock IslandPortDigitAfter Filter

theorem bound : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (n+1)^6+1≤j → j≤(n+2)^6 →
    (j+1)^4*2^((n+1)^6/20) ≤ 2^(span j (height n)) := by
  filter_upwards [eventually_ge_atTop 20] with n a
  intro j l u
  obtain ⟨h,_,_,_,e⟩ := ForestGatePaths.size a l u
  have f : 1000000≤(n+1)^6 := (show 1000000≤21^6 by decide).trans
    (Nat.pow_le_pow_left (by omega) 6)
  have v : gap j ≤ clock j :=
    (Nat.log2_lt (by omega : 6*j≠0)).mpr ((show 6*j≤7*j by omega).trans_lt Nat.lt_log2_self)
  have c : j+1 ≤ 2^clock j := (show j+1≤7*j by omega).trans (Nat.lt_log2_self.le)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 4)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold span height; omega)

theorem pack : ∀ᶠ n : ℕ in atTop,
    let d := extra n + 1
    d*(2^((n+1)^6/40)*(n+1)*d*IslandPortPostFork.fee d) ≤ 2^((n+1)^6/20) := by
  filter_upwards [eventually_ge_atTop 20] with n a
  let j := (n+1)^6
  let d := extra n+1
  have f : 1000000≤j := (show 1000000≤21^6 by decide).trans
    (Nat.pow_le_pow_left (by omega) 6)
  have v := wide f
  have c : j+1 ≤ 2^clock j := (show j+1≤7*j by omega).trans (Nat.lt_log2_self.le)
  have x : d≤2^clock j := (show d≤j+1 by unfold d extra j; omega).trans c
  have y : n+1≤2^clock j := (Nat.le_self_pow (by decide : 6≠0) (n+1)).trans
    ((Nat.le_succ j).trans c)
  apply (Nat.mul_le_mul x (Nat.mul_le_mul_right (IslandPortPostFork.fee d)
    (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(j/40)) y) x))).trans
  unfold IslandPortPostFork.fee
  rw [show (8:ℕ)=2^3 by decide]
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change _ ≤ j/20
  have hd : d=j/100+1 := rfl
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateCapacity.bound, #[`ForestGatePaths.size,`StripGateClock.span]),
      (`ForestGateCapacity.pack, #[`IslandPortDigitAfter.wide,`IslandPortPostFork.fee])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateCapacity
