import SlowDepth
import UniformMinimum

namespace MovingGoal
open GuardArmStrip SlowDepth CollatzGoal Filter PrimitiveRoots WordCover

/-- No observation window can remove an edge already at its permanent status. -/
theorem lower (T L H : ℕ) (u : H ≤ T+1) : perm T H ≤ mass T L H := by
  obtain ⟨M,e,l⟩ := ((UniformMinimum.uniform T).and (eventually_ge_atTop L)).exists
  unfold perm
  rw [← e H u]
  unfold mass
  apply Finset.sum_le_sum
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases p : 2^h ≤ x ∧ Strip T M x
  · have q : 2^h ≤ x ∧ Strip T L x :=
      ⟨p.1, fun j => p.2 ⟨j.val, by have := j.isLt; omega⟩⟩
    simp [bit,p,q]
  simp [bit,p]

theorem criterion (H : ℕ → ℕ) (g : Tendsto H atTop atTop)
    (u : ∀ T, H T ≤ T+1) :
    FinalBound ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, mass T L (H T) ≤ C := by
  rw [SlowDepth.criterion H g]
  constructor
  · rintro ⟨C,f⟩
    refine ⟨C,f.mono ?_⟩
    intro T b
    obtain ⟨L,e⟩ := (UniformMinimum.uniform T).exists
    exact ⟨L,by rw [e _ (u T)]; exact b⟩
  · rintro ⟨C,f⟩
    exact ⟨C,f.mono fun T ⟨L,b⟩ => (lower _ _ _ (u T)).trans b⟩

theorem logClock :
    FinalBound ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, mass T L T.log2 ≤ C := by
  apply criterion
  · apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2^n)] with T l
    exact (Nat.le_log2 (show T≠0 from (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) l).ne')).mpr l
  · intro T
    exact le_trans (Nat.log2_le_self _) (by omega)

open GuardArmMeter

/-- At depth zero both the meter and the mass are zero. -/
theorem meterBound (C T L H : ℕ) :
    meter T L H ≤ C * 2^(H-1) ↔ mass T L H ≤ (C:ℝ) := by
  cases H with
  | zero => simp [meter,mass]
  | succ h =>
    rw [Nat.succ_sub_one, ← Nat.cast_le (α:=ℝ), meterEq,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (C:ℝ),
      mul_le_mul_iff_right₀ (by positivity)]

theorem integer :
    FinalBound ↔ ∃ C : ℕ, ∀ N : ℕ, ∃ T ≥ N, ∃ L : ℕ,
      meter T L T.log2 ≤ C * 2^(T.log2-1) := by
  rw [logClock]
  constructor
  · rintro ⟨C,f⟩
    obtain ⟨c,u⟩ := exists_nat_gt C
    refine ⟨c,fun N => ?_⟩
    obtain ⟨T,⟨L,w⟩,b⟩ := (f.and_eventually (eventually_ge_atTop N)).exists
    exact ⟨T,b,L,(meterBound _ _ _ _).mpr (w.trans u.le)⟩
  · rintro ⟨C,f⟩
    refine ⟨C,frequently_atTop.2 ?_⟩
    intro N
    obtain ⟨T,b,L,w⟩ := f N
    exact ⟨T,b,L,(meterBound _ _ _ _).mp w⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MovingGoal.lower, #[`UniformMinimum.uniform, `HubVariance.mono]),
      (`MovingGoal.criterion, #[`SlowDepth.criterion, `UniformMinimum.uniform, `MovingGoal.lower]),
      (`MovingGoal.logClock, #[`MovingGoal.criterion]),
      (`MovingGoal.meterBound, #[`GuardArmMeter.meterEq]),
      (`MovingGoal.integer, #[`MovingGoal.logClock, `MovingGoal.meterBound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MovingGoal
