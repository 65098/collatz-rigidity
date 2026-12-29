import PooledWidth

namespace PooledCriterion
open Finset Classical PooledHit PooledSource LandingBudget
noncomputable section
variable {n H c : ℕ}

theorem cover (n H : ℕ) :
    (origin n H).card * (levels n).card ≤ 4*∑ b ∈ levels n, (kept n H b).card := by
  let B := levels n
  have enough (x : ℕ) : B.card ≤ 4*(B.filter fun b => spent x (620*n) b ≤ 88).card := by
    let S := B.filter fun b => ¬spent x (620*n) b ≤ 88
    have sub : S ⊆ B := filter_subset ..
    have p : (S.card:ℝ)*88 ≤ 2*(620*n:ℕ) := by
      rw [←nsmul_eq_mul,←sum_const]
      apply le_trans _ (budget x _ B)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sum_nonneg fun _ _ => nonneg ..))
      exact sum_le_sum fun b a => (lt_of_not_ge (mem_filter.mp a).2).le
    have q : S.card*88 ≤ 2*(620*n) := by exact_mod_cast p
    have size : B.card = 22*n+1 := by unfold B levels; rw [Nat.card_Icc];omega
    have e := card_filter_add_card_filter_not (s:=B) (fun b => spent x (620*n) b ≤ 88)
    unfold S at q
    omega
  have cnt (b : ℕ) : (kept n H b).card =
      ∑ x ∈ origin n H, if spent x (620*n) b ≤ 88 then (1:ℕ) else 0 := by simp [kept]
  simp_rw [cnt]
  rw [sum_comm,mul_sum,←smul_eq_mul (origin n H).card,←sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact enough x

def mean (n H : ℕ) : ℝ :=
  (∑ b ∈ levels n, ((pairs n H b).card:ℝ) / 2^b) / (levels n).card

theorem control (a : 2^40 ≤ n) (G : heightOK n H) :
    ((origin n H).card:ℝ) / 2^(100*n) ≤ 1412 * mean n H := by
  have p : 0 < (levels n).card := card_pos.mpr ⟨26*n,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have one (b) (u : b ∈ levels n) :
      ((kept n H b).card:ℝ) ≤ (353*(2:ℝ)^(100*n)) * (((pairs n H b).card:ℝ)/2^b) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mpr
    rw [mul_comm _ ((pairs n H b).card:ℝ)]
    exact_mod_cast (PooledWidth.row a G u)
  have r : ((origin n H).card:ℝ) * (levels n).card ≤
      4*∑ b ∈ levels n, ((kept n H b).card:ℝ) := by exact_mod_cast cover n H
  have t := r.trans (mul_le_mul_of_nonneg_left (sum_le_sum one) (by norm_num))
  rw [←mul_sum] at t
  unfold mean
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ C L : ℕ, ∀ n > L, ∀ H, heightOK n H → 1 ≤ (C:ℝ)*mean n H := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  have pc := Nat.two_pow_pos c
  refine ⟨5648*c,L+2^40+(204*c)^3+100*c+2+2^c,?_⟩
  intro n N H G
  have v : 100*n < 2^(100*n) := Nat.lt_two_pow_self
  have q := frequent (by omega : (204*c)^3+100*c+2+2^c ≤ n) H (h _ (by omega))
  have w : (1:ℝ) ≤ 4*c*(((origin n H).card:ℝ)/2^(100*n)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast q
  push_cast
  linarith only [w,mul_le_mul_of_nonneg_left (control (by omega) G) (Nat.cast_nonneg (α:=ℝ) c)]

def Bound : Prop := ∀ C L : ℕ, ∃ n > L, ∃ H, heightOK n H ∧ (C:ℝ)*mean n H < 1

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,N,H,g,b⟩ := p c L
  exact b.not_ge (f n N H g)
#print axioms sufficient
end
end PooledCriterion
