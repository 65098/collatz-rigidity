import SyracuseWindow
namespace SyracuseCriterion
open Finset Classical NearLanding NearSites SyracuseLift SyracuseSmooth SyracuseWindow PooledSource
noncomputable section

/-- Every single cut has a positive proportion of distinct landing sites,
    uniformly over the certification height and the allowed window widths. -/
theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      2^b ≤ D*(sites n H k b).card := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  obtain ⟨m,g,t⟩ := absorb c
  refine ⟨6144000*c*3^m,L+(204*c)^3+100*c+2+2^c+160*c+2+
    2^((A c+1)*(A c+1)),?_⟩
  intro n k a e H b B
  have pc := Nat.two_pow_pos c
  have pc2 := Nat.two_pow_pos ((A c+1)*(A c+1))
  have r : k ≤ k*k := Nat.le_mul_of_pos_right k (by omega)
  have p : 2 ≤ k := by omega
  have d : 42*k ≤ 100*n := by omega
  have f (i) (u : i ≤ n) (w : n ≤ i+k) :
      2^(100*i) ≤ 16*c*(core i k H c).card := by
    have big : 100*i < 2^(100*i) := Nat.lt_two_pow_self
    exact mass p (by omega) (by omega)
      (frequent (by omega : (204*c)^3+100*c+2+2^c ≤ i) H (h _ (by omega)))
  have y := uniform p d e (by omega) B f g
  have z : (2:ℝ)^b ≤ 6144000*c*3^m*(sites n H k b).card := by
    linarith only [y,mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (2:ℝ)^b)]
  exact_mod_cast z

def Bound := ∀ D L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
  ∃ H ≥ 2, ∃ b ∈ cuts n k, D*(sites n H k b).card < 2^b

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,k,l,d,H,_,b,B,z⟩ := p c L
  exact z.not_ge (f n k l d H b B)

theorem averaged (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H,
      1 ≤ (D:ℝ)*mean n H k := by
  obtain ⟨D,L,g⟩ := necessary bad
  refine ⟨D,L,?_⟩
  intro n k a d H
  have p : 0 < (cuts n k).card := by unfold cuts;rw [Nat.card_Icc];omega
  unfold mean
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_sum]
  have e : ((cuts n k).card:ℝ) = ∑ _ ∈ cuts n k, (1:ℝ) := by simp
  rw [e]
  apply sum_le_sum
  intro b B
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast g n k a d H b B
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`NearColumns.bounds, #[`NearColumns.form,`IslandPortRatioFutureDrop.affine]),
    (`ColumnBill.price, #[`NearColumns.locate,`NearColumns.unique]),
    (`ColumnBill.cover, #[`ColumnBill.price,`ColumnBill.reaches]),
    (`ColumnCrowd.single, #[`NearColumns.countBoxes]),
    (`ColumnCrowd.control, #[`ColumnCrowd.one]),
    (`ColumnCriterion.many, #[`ColumnCrowd.control,`ColumnBill.cover,`NearCriterion.reserve]),
    (`ColumnCriterion.sufficient, #[`ColumnCriterion.necessary,`DensityTargets.criterion]),
    (`ColumnKernel.paid, #[`ColumnKernel.reduce]),
    (`ColumnExcess.control, #[`ColumnExcess.level,`ColumnKernel.paid]),
    (`ColumnMoment.bounded, #[`ColumnMoment.one]),
    (`SyracuseBalance.link, #[`Erdos1135.ND.PositiveDensity.sum_ndSyracuseFullReverseLabelMass_eq_syracPMF]),
    (`SyracuseBalance.balance, #[`SyracuseBalance.link,`SyracuseBalance.splitLabel]),
    (`SyracusePair.pair, #[`DeepFork.shadow,`SyracusePair.childE,`SyracusePair.childO]),
    (`SyracuseOccupation.step, #[`SyracusePair.pair]),
    (`SyracuseOccupation.bound, #[`SyracuseBalance.balance,`SyracuseOccupation.advance]),
    (`SyracuseSmooth.smooth, #[`Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six,`SyracuseSmooth.repeatBound]),
    (`SyracusePool.point, #[`SyracuseOccupation.bound,`SyracusePool.sumInc]),
    (`SyracusePool.pool, #[`SyracusePool.point,`SyracuseSmooth.smooth]),
    (`SyracuseLift.mass, #[`NearCriterion.reserve,`StoppedVariance.maximal]),
    (`SyracuseLift.embed, #[`SyracuseLift.zeros,`PortResidualBand.atLayer]),
    (`SyracuseReach.hit, #[`SyracuseLift.embed,`SyracuseReach.descent19]),
    (`SyracuseCharge.pay, #[`SyracuseReach.hit,`NearColumns.unique,`ColumnKernel.reduce]),
    (`SyracuseWindow.collect, #[`SyracuseCharge.lower]),
    (`SyracuseWindow.uniform, #[`SyracuseWindow.collect,`SyracusePool.pool]),
    (`SyracuseCriterion.necessary, #[`SyracuseWindow.uniform,`SyracuseWindow.absorb,`SyracuseLift.mass,`PooledSource.frequent,`CollatzDensity.shellDensity]),
    (`SyracuseCriterion.averaged, #[`SyracuseCriterion.necessary]),
    (`SyracuseCriterion.sufficient, #[`SyracuseCriterion.necessary,`DensityTargets.criterion])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end SyracuseCriterion
