import OddVisitLanding

namespace OddVisitLocal
open Finset PortResidualSum PortResidualSpan OddVisitBlock OddVisitCenter
open OddVisitHeavy OddVisitLanding LandingTotal
noncomputable section
variable {n c : ℕ}

def last (c n : ℕ) := keep c (2*(n*n)-clock c n) (2*(n*n))

theorem rangeSize (a : 2*(c+1) ≤ n) :
    last c n ⊆ bands c n ∧ (last c n).card ≤ 3*clock c n := by
  let m := clock c n
  have u : m ≤ n*n := Nat.mul_le_mul_right n a
  have hn : 0 < n := by omega
  have p : 0 < m := by unfold m clock; positivity
  have q : 2*c*(2*(n*n)) ≤ m*m := by
    unfold m clock
    nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))]
  constructor
  · intro s S
    obtain ⟨j,d,D,h⟩ := mem_filter.mp S
    obtain ⟨l,r⟩ := mem_Icc.mp D
    exact mem_filter.mpr ⟨j,d,mem_Icc.mpr ⟨by change clock c n ≤ n*n at u; omega,r⟩,h⟩
  have sub : last c n ⊆ Icc (n*n-m) (n*n+m/2) := by
    intro s S
    obtain ⟨_,d,D,h⟩ := mem_filter.mp S
    obtain ⟨l,r⟩ := mem_Icc.mp D
    obtain ⟨x,y⟩ := mem_Icc.mp (centerRange h r q)
    change 2*(n*n)-m ≤ d at l
    exact mem_Icc.mpr (by omega)
  apply (card_le_card sub).trans
  change _ ≤ 3*m
  rw [Nat.card_Icc]
  omega

theorem localHeavy (a : 2*(c+1) ≤ n) (H : ℕ)
    (h : ∀ d ∈ Icc (n*n) (2*(n*n)), 0 < d ∧ 2^d ≤ c * FoldShell.sum FoldShell.live (2^d) (2^d)) :
    clock c n < 16*c*((heavy c n H) ∩ last c n).card := by
  let R := 2*(n*n)
  let m := clock c n
  let F := heavy c n H ∩ last c n
  let S := last c n \ F
  have u : m ≤ n*n := Nat.mul_le_mul_right n a
  have q : 2*c*R ≤ m*m := by
    unfold R m clock
    nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))]
  have j (d) (D : d ∈ Icc (R-m) R) := h d (mem_Icc.mpr
    ⟨by have := (mem_Icc.mp D).1;unfold R at *;omega,(mem_Icc.mp D).2⟩)
  have l := lower F q H j
  have eq : (Icc (R-m) R).card = m+1 := by rw [Nat.card_Icc];unfold R;omega
  change ((Icc (R-m) R).card:ℝ) ≤ 8*c*F.card +
      K c * (2*(m:ℝ)+1) * ∑ s ∈ S, pool R m H s at l
  rw [eq] at l
  push_cast at l
  have f : K c*(2*m+1) ≤ E c*n := by
    unfold E
    rw [mul_assoc (K c)]
    apply Nat.mul_le_mul_left
    unfold m clock
    nlinarith
  have one (s) (b : s ∈ S) :
      6*(K c:ℝ)*(2*m+1)*pool R m H s ≤ 1 := by
    obtain ⟨i,k⟩ := mem_sdiff.mp b
    have w : 6*(E c:ℝ)*n*pool R m H s < 1 :=
      lt_of_not_ge fun g => k (mem_inter.mpr ⟨mem_filter.mpr ⟨(rangeSize a).1 i,g⟩,i⟩)
    apply le_trans _ w.le
    apply mul_le_mul_of_nonneg_right _ (by unfold pool; positivity)
    rw [mul_assoc 6,mul_assoc 6]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast f) (by norm_num)
  have b := sum_le_sum one
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at b
  have sc : S.card ≤ 3*m := (card_le_card sdiff_subset).trans (rangeSize a).2
  by_contra! z
  have v : 16*(c:ℝ)*F.card ≤ m := by exact_mod_cast z
  have w : (S.card:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast sc
  linarith only [l,v,w,b]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, ∀ n > L, ∀ H, HeightOK c n H →
      clock c n < 16*c*(large c n H ∩ last c n).card := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  refine ⟨c,L+2^40+4+2*c+216*E c,?_⟩
  intro n N H big
  have sub : heavy c n H ∩ last c n ⊆ large c n H ∩ last c n :=
    inter_subset_inter (included (by omega) big) (Subset.refl _)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (card_le_card sub))
  apply localHeavy (by omega) H
  intro d D
  have j := (mem_Icc.mp D).1
  have k : n ≤ d := by nlinarith
  have : d < 2^d := Nat.lt_two_pow_self
  exact ⟨by omega,h _ (by omega)⟩

def Bound := ∀ c L : ℕ, ∃ n > L, ∃ H, HeightOK c n H ∧
    16*c*(large c n H ∩ last c n).card ≤ clock c n

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,N,H,g,b⟩ := p c L
  exact (f n N H g).not_ge b

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`OddVisitBudget.balance, #[`OddVisitBudget.fork,`OddVisitBudget.next]),
    (`OddVisitBudget.visits, #[`OddVisitBudget.balance]),
    (`OddVisitCenter.point, #[`CentralSupport.uniform,`OddVisitCenter.split,`CentralSupport.concentration]),
    (`OddVisitBlock.avg, #[`OddVisitBlock.unpack,`PortResidualSpan.centerRange]),
    (`OddVisitBlock.lower, #[`OddVisitBudget.visits,`OddVisitCenter.point,`OddVisitBlock.avg]),
    (`OddVisitHeavy.sufficient, #[`OddVisitHeavy.necessary]),
    (`OddVisitHeavy.frequent, #[`OddVisitBlock.lower]),
    (`OddVisitLanding.sufficient, #[`OddVisitLanding.necessary]),
    (`OddVisitLanding.layerCost, #[`LandingRefined.layer,`DensityDescent.small]),
    (`OddVisitLanding.included, #[`OddVisitLanding.layerCost]),
    (`OddVisitLocal.localHeavy, #[`OddVisitBlock.lower,`OddVisitLocal.rangeSize]),
    (`OddVisitLocal.necessary, #[`OddVisitLocal.localHeavy,`OddVisitLanding.included,`CollatzDensity.shellDensity]),
    (`OddVisitLocal.sufficient, #[`OddVisitLocal.necessary,`DensityTargets.criterion])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end OddVisitLocal
