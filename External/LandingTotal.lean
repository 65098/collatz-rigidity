import LandingSupport
namespace LandingTotal
open Finset PortResidualSum PortResidualSpan LandingSupport DensitySquare DensityDescent
noncomputable section
variable {c n H : ℕ}

def total (c n H : ℕ) : ℝ :=
  ∑ s ∈ keep c (n*n) (2*(n*n)), mean (min (2*(n*n)) (2*s+2*(c+1)*n)) H s

def HeightOK (c n H : ℕ) : Prop :=
  ∀ s ∈ keep c (n*n) (2*(n*n)), 2^(6*bits s) ≤ H

theorem available (c n : ℕ) : ∃ H, HeightOK c n H := by
  refine ⟨(keep c (n*n) (2*(n*n))).sup (fun s => 2^(6*bits s)),?_⟩
  intro s h
  exact le_sup (f:=fun s => 2^(6*bits s)) h

theorem charge (a : 2^40+4+2*c ≤ n) (big : HeightOK c n H) :
    (DensityFast.bill c (n*n) (2*(n*n)) (2*(c+1)*n) H:ℝ) / 3^(2*(n*n)) ≤
      2116 * total c n H := by
  unfold DensityFast.bill total
  rw [Nat.cast_sum,sum_div,mul_sum]
  apply sum_le_sum
  intro s S
  obtain ⟨j,d,D,h⟩ := mem_filter.mp S
  have t := Nat.le_of_lt_succ (mem_range.mp j)
  have q : 2*c*(2*(n*n)) ≤ 2*(c+1)*n*(2*(c+1)*n) := by
    nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))]
  have v : 2*n+2*(c+1)*n ≤ n*n := by nlinarith
  have x := (mem_Icc.mp (centerRange h (mem_Icc.mp D).2 q)).2
  have y := (mem_Icc.mp D).1
  have w : 2^40 ≤ s := by omega
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (3:ℝ)^(2*(n*n)) = 3^s * 3^(2*(n*n)-s) by rw [←pow_add,Nat.add_sub_of_le t],
    mul_div_mul_right _ _ (by positivity)]
  exact control w (big s S)

/-- Pending estimate on actual site-time pairs after averaging across heights. -/
def Bound := ∀ c L : ℕ, ∃ n > L, ∃ H, HeightOK c n H ∧
    4232*(D c:ℝ)*total c n H ≤ n

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityFast.sufficient
  intro c L
  obtain ⟨n,t,H,g,b⟩ := p c (L+2^40+4+2*c)
  refine ⟨n,by omega,H,?_⟩
  have u := mul_le_mul_of_nonneg_left (charge (by omega) g) (by positivity : 0 ≤ 2*(D c:ℝ))
  rw [←mul_div_assoc] at u
  have m := u.trans (show 2*(D c:ℝ)*(2116*total c n H) ≤ n by linarith only [b])
  rw [div_le_iff₀ (by positivity)] at m
  exact_mod_cast m

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
      (`LandingBudget.budget, #[`LandingBudget.paid]),
      (`LandingBudget.line, #[`LandingBudget.estimate]),
      (`LandingWidth.width, #[`LandingBudget.line,`DensityLanding.narrow]),
      (`LandingAverage.many, #[`LandingBudget.budget]),
      (`LandingLinear.linear, #[`LandingAverage.average,`LandingLinear.margin]),
      (`LandingSupport.price, #[`LandingWidth.width,`DensityLanding.landing]),
      (`LandingSupport.control, #[`LandingSupport.price,`LandingAverage.cover]),
      (`LandingSupport.full, #[`LandingSupport.mean]),
      (`LandingTotal.available, #[`LandingTotal.HeightOK]),
      (`LandingTotal.charge, #[`LandingSupport.control]),
      (`LandingTotal.sufficient, #[`LandingTotal.charge,`DensityFast.sufficient])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end LandingTotal
