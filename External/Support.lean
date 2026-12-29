import Density
import Proofs.CentralSupport
import Proofs.ReachEnergy
import Proofs.EnergyProgress

namespace CollatzDensity
theorem necessarySupport (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ B L : ℕ, ∀ d≥L, 3^d ≤ B * CoverProgress.support (2^d) d (2^d) := by
  obtain ⟨A,L,g⟩ := shellDensity h
  refine ⟨(51*A)^3,L,?_⟩
  intro d q
  have r : d<2^d := Nat.lt_two_pow_self
  apply DepthBarrier.supportLower
  rw [WordClasses.residualSplit _ _ (by omega),Nat.mul_add]
  exact Nat.le_trans (g _ (by omega)) (Nat.le_add_right _ _)

theorem convergenceFromSupport
    (sparse : ∀ B L : ℕ, ∃ d, L<d ∧ B * CoverProgress.support (2^d) d (2^d) < 3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨B,L,g⟩ := necessarySupport ⟨x,p,h⟩
  obtain ⟨d,q,t⟩ := sparse B L
  exact Nat.not_lt_of_ge (g d (by omega)) t

theorem necessaryBands (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ A L : ℕ, ∀ l≥L, ∃ k<2*l,
      9*7^k ≤ 160*A^2*3^k*EnergyProgress.bad l k := by
  obtain ⟨A,L,g⟩ := shellDensity h
  refine ⟨A,L+1,?_⟩
  intro l p
  apply EnergyProgress.persistent A l (by omega)
  intro d q _
  have r : d<2^d := Nat.lt_two_pow_self
  unfold EnergyProgress.residual
  rw [WordClasses.residualSplit _ _ (by omega),Nat.mul_add]
  exact Nat.le_trans (g _ (by omega)) (Nat.le_add_right _ _)

theorem necessaryReachBands (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ A L : ℕ, ∀ l≥L, ∃ k<2*l,
      9*7^k ≤ 160*A^2*3^k*ReachEnergy.support l (2*l) k := by
  obtain ⟨A,L,g⟩ := shellDensity h
  refine ⟨A,L+1,?_⟩
  intro l p
  apply ReachEnergy.persistent A l (by omega)
  intro d q _
  have r : d<2^d := Nat.lt_two_pow_self
  unfold EnergyProgress.residual
  rw [WordClasses.residualSplit _ _ (by omega),Nat.mul_add]
  exact Nat.le_trans (g _ (by omega)) (Nat.le_add_right _ _)

theorem necessaryCenter (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, ∀ d≥L, 3^d ≤ (51*(2*c))^3 *
      CentralSupport.weight d (2^d) (CentralSupport.center c d) := by
  obtain ⟨c,L,g⟩ := shellDensity h
  refine ⟨c,L+1,?_⟩
  intro d q
  have r : d<2^d := Nat.lt_two_pow_self
  exact CentralSupport.necessary c d (2^d) (by omega) (g _ (by omega))

theorem convergenceFromWindow
    (test : ∀ c L : ℕ, ∃ d, L<d ∧
      (51*(2*c))^3 * CentralSupport.window c d (2*2^d) < 3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨c,L,g⟩ := necessaryCenter ⟨x,p,h⟩
  obtain ⟨d,q,t⟩ := test c L
  exact Nat.not_lt_of_ge (Nat.le_trans (g d (by omega))
    (Nat.mul_le_mul_left _ (CentralSupport.compareWindow c d _))) t

open Lean in
run_cmd do
  for n in #[`CollatzDensity.necessaryCenter, `CollatzDensity.convergenceFromWindow,
      `CollatzDensity.necessaryReachBands, `CollatzDensity.necessarySupport, `CollatzDensity.convergenceFromSupport, `CollatzDensity.necessaryBands] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
  let env ← getEnv
  let mut todo := #[`CollatzDensity.convergenceFromWindow]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless (`CollatzDensity).isPrefixOf n || (`CentralSupport).isPrefixOf n do continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[`CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample,
      `CentralSupport.variance, `CoverProgress.exceptionalTail, `CentralSupport.compareWindow] do
    unless seen.contains n do throwError "Missing dependency {n}"
  logInfo "Central window dependency check passed"
end CollatzDensity
