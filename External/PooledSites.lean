import PooledClock
namespace PooledSites
open Finset PooledSource PooledHit PooledClock
noncomputable section
variable {n H : ℕ}

theorem rate (a : 2^40 ≤ n) :
    (span n:ℝ) ≤ 70000 * Real.sqrt ((n:ℝ)*(n.log2+1)) := by
  let r := Real.sqrt ((n:ℝ)*(n.log2+1))
  have h : 40 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr a
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have y : 1 ≤ r := by
    apply Real.one_le_sqrt.mpr
    exact one_le_mul_of_one_le_of_one_le p (by simp)
  have m : (Nat.sqrt (200*n.log2*n):ℝ) ≤ 15*r := by
    have q : ((Nat.sqrt (200*n.log2*n)):ℝ)^2 ≤ 200*n.log2*(n:ℝ) := by
      rw [sq]
      exact_mod_cast Nat.le_sqrt.mp (le_refl (Nat.sqrt (200*n.log2*n)))
    have g : r^2 = (n:ℝ)*(n.log2+1) := Real.sq_sqrt (by positivity)
    nlinarith [show 0 ≤ (n:ℝ)*n.log2 by positivity]
  have j : ↑((bands n).sup LandingDeviation.error : ℕ) ≤ 6000*r := by
    by_cases e : (bands n).Nonempty
    · obtain ⟨s,S,z⟩ := exists_mem_eq_sup (bands n) e LandingDeviation.error
      rw [z]
      obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp S).1
      have g : Real.log (s:ℝ) ≤ 2*(n.log2+1:ℝ) := by
        have k : s ≤ 2^(n.log2+7) := by
          have v : n < 2^(n.log2+1) := Nat.lt_log2_self
          rw [pow_succ] at v
          rw [pow_add]
          omega
        have t := Real.log_le_log (by exact_mod_cast (by omega : 0<s) : 0 < (s:ℝ))
          (show (s:ℝ) ≤ (2:ℝ)^(n.log2+7) by exact_mod_cast k)
        rw [Real.log_pow] at t
        push_cast at t
        have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        have i : (40:ℝ) ≤ n.log2 := by exact_mod_cast h
        nlinarith
      have t : Real.sqrt ((s:ℝ)*Real.log s) ≤ 11*r := by
        apply Real.sqrt_le_iff.mpr
        have v : (s:ℝ) ≤ 51*n := by exact_mod_cast u
        have b : r^2 = (n:ℝ)*(n.log2+1) := Real.sq_sqrt (by positivity)
        refine ⟨by linarith,?_⟩
        linarith only [b,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg s),
          mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ n.log2+1 by positivity),
          sq_nonneg r]
      have w := LandingRate.rate (by omega : 2^40 ≤ s)
      unfold LandingSpan.span at w
      push_cast at w
      linarith only [w,t,y]
    rw [not_nonempty_iff_eq_empty.mp e]
    simp
    linarith
  unfold span width
  push_cast
  change _ ≤ 70000*r
  linarith only [j,m,y]

def mean (n H : ℕ) : ℝ :=
  (∑ b ∈ levels n, ((sites n H b).card:ℝ) / 2^b) / (levels n).card

theorem compare (a : 2^40 ≤ n) :
    PooledCriterion.mean n H ≤ (span n:ℝ)*mean n H := by
  unfold PooledCriterion.mean mean
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b B
  rw [←mul_div_assoc,mul_comm (span n:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (price (H:=H) a B)

def Bound := ∀ C L : ℕ, ∃ n > L, ∃ H, heightOK n H ∧
  (C:ℝ)*Real.sqrt ((n:ℝ)*(n.log2+1))*mean n H < 1

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply PooledCriterion.sufficient
  intro C L
  obtain ⟨n,N,H,G,g⟩ := p (C*70000) (L+2^40)
  have a : 2^40 ≤ n := by omega
  refine ⟨n,by omega,H,G,?_⟩
  have z : 0 ≤ mean n H := by unfold mean; positivity
  apply lt_of_le_of_lt _ g
  push_cast
  rw [mul_assoc (C:ℝ) 70000,mul_assoc (C:ℝ)]
  exact mul_le_mul_of_nonneg_left ((compare a).trans (mul_le_mul_of_nonneg_right (rate a) z))
    (by positivity)


theorem available (n : ℕ) : ∃ H, heightOK n H := by
  refine ⟨(bands n).sup (fun s => 2^(6*DensityDescent.bits s)),?_⟩
  exact fun _ h => le_sup (f:=fun s => 2^(6*DensityDescent.bits s)) h

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`PooledSource.bill, #[`LandingConcentration.tail]),
    (`PooledSource.rare, #[`PooledSource.bill,`CentralSupport.uniform]),
    (`PooledSource.frequent, #[`PooledSource.rare,`CentralSupport.concentration]),
    (`PooledHit.before, #[`OddCharge.ordered,`ChargeLanding.splitOdds]),
    (`PooledHit.bridge, #[`PooledHit.before,`DensityLanding.landing,`DensityDescent.descend]),
    (`PooledWidth.same, #[`GuardPackSpace.line]),
    (`PooledWidth.width, #[`PooledWidth.same,`LandingBudget.line]),
    (`PooledWidth.row, #[`PooledHit.bridge,`PooledWidth.width]),
    (`PooledCriterion.cover, #[`LandingBudget.budget]),
    (`PooledCriterion.control, #[`PooledWidth.row,`PooledCriterion.cover]),
    (`PooledCriterion.necessary, #[`PooledCriterion.control,`PooledSource.frequent,`CollatzDensity.shellDensity]),
    (`PooledCriterion.sufficient, #[`PooledCriterion.necessary,`DensityTargets.criterion]),
    (`PooledClock.stamp, #[`LandingDeviation.clock,`GuardPackSpace.line]),
    (`PooledClock.price, #[`PooledClock.near]),
    (`PooledSites.rate, #[`LandingRate.rate]),
    (`PooledSites.available, #[`PooledHit.heightOK]),
    (`PooledSites.sufficient, #[`PooledSites.rate,`PooledSites.compare,`PooledCriterion.sufficient])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end PooledSites
