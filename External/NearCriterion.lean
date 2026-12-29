import NearSites
import LocalDensityGain

namespace NearCriterion
open Finset Classical PooledSource StoppedVariance NearLanding NearSites
noncomputable section
variable {n H k R c : ℕ}

theorem reserve (p : 2 ≤ k) (d : 20*k ≤ 100*n) (a : 160*c*k ≤ R*R)
    (q : 2^(100*n) ≤ 4*c*(origin n H).card) :
    2^(100*n) ≤ 8*c*(normal n H k R).card := by
  let E := (Ico (2^(100*n)) (2^(100*n)+2^(100*n))).filter fun x => breach R x (20*k)
  have sub : origin n H ⊆ normal n H k R ∪ E := by
    intro x X
    by_cases g : breach R x (20*k)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp X).1,g⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨X,g⟩)
  have z : E.card*(R*R) ≤ 20*k*2^(100*n) := maximal _ _ _ _ d
  have b : 8*c*E.card ≤ 2^(100*n) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 20*k)
    linarith only [z,Nat.mul_le_mul_left E.card a]
  have s := (card_le_card sub).trans (card_union_le ..)
  linarith only [q,b,Nat.mul_le_mul_left c s]

theorem sq (i : ℕ) : i ≤ (i.sqrt+1)*(i.sqrt+1) :=
  (Nat.sqrt_lt.mp (Nat.lt_succ_self i.sqrt)).le

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ C L : ℕ, ∀ n k : ℕ, L < k → 20*k ≤ 100*n → ∀ H,
      1 ≤ (C:ℝ)*(k.sqrt+1)*mean n H k := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  let A := (160*c).sqrt+1
  refine ⟨8*c*706*(10*A+50),5*(L+(204*c)^3+100*c+2+2^c)+(2*A)*(2*A)+2,?_⟩
  intro n k l d H
  let R := A*(k.sqrt+1)
  have p : 2 ≤ k := by omega
  have v : R ≤ k := by
    have w : 2*A ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    have u : k.sqrt*k.sqrt ≤ k := Nat.le_sqrt.mp le_rfl
    have : 0 < A := Nat.succ_pos _
    unfold R
    nlinarith
  have a : 160*c*k ≤ R*R := by
    unfold R
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (sq _) (sq _)
  have pc := Nat.two_pow_pos c
  have big : 100*n < 2^(100*n) := Nat.lt_two_pow_self
  have q := frequent (by omega : (204*c)^3+100*c+2+2^c ≤ n) H (h _ (by omega))
  have w : (1:ℝ) ≤ 8*c*(((normal n H k R).card:ℝ)/2^(100*n)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast reserve p d a q
  have t : 10*(R:ℝ)+50 ≤ (10*(A:ℝ)+50)*(k.sqrt+1) := by
    unfold R
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k.sqrt]
  have m : 0 ≤ mean n H k := by unfold mean; positivity
  have y := mul_le_mul_of_nonneg_left (control (H:=H) p d v) (show 0 ≤ 8*(c:ℝ) by positivity)
  push_cast
  linarith only [w,y,mul_le_mul_of_nonneg_right t
    (show 0 ≤ 8*(c:ℝ)*706*mean n H k by positivity)]

def Bound := ∀ C L : ℕ, ∃ n k : ℕ, L < k ∧ 20*k ≤ 100*n ∧
  ∃ H ≥ 2, (C:ℝ)*(k.sqrt+1)*mean n H k < 1

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,k,l,d,H,_,b⟩ := p c L
  exact b.not_ge (f n k l d H)

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`StoppedVariance.maximal, #[`StoppedVariance.full]),
    (`NearLanding.hit, #[`NearLanding.descent]),
    (`NearWidth.width, #[`PooledWidth.same,`LandingBudget.line]),
    (`NearWidth.near, #[`GuardPackSpace.line]),
    (`NearSites.miss, #[`PortResidualBand.atLayer,`WordCover.frontAll]),
    (`NearSites.row, #[`NearSites.size,`NearLanding.hit,`NearWidth.width]),
    (`NearSites.control, #[`NearSites.row,`NearSites.cover]),
    (`NearCriterion.reserve, #[`StoppedVariance.maximal]),
    (`NearCriterion.necessary, #[`NearSites.control,`NearCriterion.reserve,`PooledSource.frequent,`CollatzDensity.shellDensity]),
    (`NearCriterion.sufficient, #[`NearCriterion.necessary,`DensityTargets.criterion]),
    (`LocalDensityGain.oddBound, #[`LocalDensityGain.oddSplit]),
    (`LocalDensityGain.prefixBound, #[`LocalDensityGain.oddBound,`LocalDensityGain.splitGood]),
    (`LocalDensityGain.upper, #[`LocalDensityGain.prefixBound,`LocalDensityGain.complement])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end NearCriterion
