import GuardSourceGrid
import DepthPool

namespace DepthTree
open GuardSourceTower GuardSourceGrid DepthPool Filter Classical
noncomputable section

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) : ¬Summable (mass pool) := by
  have t := SparseFilter.remove _ _ (SafeSources.survives bad) (DepthPool.paid 0)
  have v := SparseFilter.remove _ _ t (DepthPool.paid 1)
  intro s
  apply v
  apply (s.mul_left 2).congr
  intro h
  unfold mass pool SafeSources.pool SourceDensity.pool GuardRunStack.rate
  rw [GuardArmWalk.asSum,pow_succ]
  simp [WordCover.bit,Finset.filter_filter,and_assoc]
  field_simp

theorem retain (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (w d : ℕ) :
    ¬Summable (mass (rows pool w d)) := by
  induction d with
  | zero => exact survives bad
  | succ d ih =>
    apply GuardSourceBloom.retain _ ih
    intro h x m
    have p := GuardSourceGrid.sub pool w d h m
    have r := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).1
    rwa [pow_succ']

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (w d : ℕ) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(rows pool w d h).card := by
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2 * (rows pool w d h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply retain bad w d
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  unfold mass
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast l.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h))

theorem branch {w d h x : ℕ}
    (u : x∈rows pool w (d+1) h) :
    ∃ y : ℕ → ℕ, ∀ r<2^w, ∃ j, h+w<j ∧ y r∈rows pool w d j ∧
      y r%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x (y r) ∧ OrbitWindows.Boundary (y r) := by
  have f (r : ℕ) (l : r<2^w) :
      ∃ y j, h+w<j ∧ y∈rows pool w d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
        Inherits h x y ∧ OrbitWindows.Boundary y := by
    obtain ⟨j,p,y,v,e⟩ := (Finset.mem_filter.mp u).2 r l
    have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (GuardSourceGrid.sub pool w d j v)).1).1).2
    refine ⟨y,j,p,v,e,?_,g.1.1.2⟩
    have z : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
      rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← e,Nat.mod_add_div]
    exact z ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
  choose! y g using f
  exact ⟨y,g⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthTree.survives, #[`DepthPool.paid, `SafeSources.survives, `SparseFilter.remove]),
      (`DepthTree.retain, #[`DepthTree.survives, `GuardSourceBloom.retain]),
      (`DepthTree.often, #[`DepthTree.retain, `Real.summable_one_div_nat_pow]),
      (`DepthTree.branch, #[`GuardSourceGrid.sub, `GuardSourceGrid.inheritAll])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end DepthTree
