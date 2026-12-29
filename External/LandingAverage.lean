import LandingWidth

namespace LandingAverage
open Finset Classical IslandPortRatioRelayFiber DensityLanding DensityDescent DensityFast
open LandingBudget LandingWidth
noncomputable section
variable {s d H K : ℕ} {B : Finset ℕ}

theorem many (y T : ℕ) (k : 0 < K) (room : 4*T ≤ K*B.card) :
    B.card ≤ 2*(B.filter fun b => spent y T b ≤ K).card := by
  let S := B.filter fun b => ¬spent y T b ≤ K
  have sub : S ⊆ B := filter_subset ..
  have p : (S.card:ℝ) * K ≤ 2*T := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (budget y T B)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => sum_nonneg fun _ _ => nonneg ..))
    exact sum_le_sum fun b a => (lt_of_not_ge (mem_filter.mp a).2).le
  have q : S.card*K ≤ 2*T := by exact_mod_cast p
  have t : 2*S.card ≤ B.card := by
    apply Nat.le_of_mul_le_mul_right _ k
    linarith only [q,room]
  have e := card_filter_add_card_filter_not (s:=B) (fun b => spent y T b ≤ K)
  unfold S at t
  omega

theorem cover (k : 0 < K) (room : 4*steps (bits s) ≤ K*B.card) :
    (fast d H s).card * B.card ≤ 2*∑ b ∈ B, (kept d H s b K).card := by
  unfold kept
  have cnt (b : ℕ) : ((fast d H s).filter fun y => spent y (steps (bits s)) b ≤ K).card =
      ∑ y ∈ fast d H s, if spent y (steps (bits s)) b ≤ K then (1:ℕ) else 0 := by simp
  simp_rw [cnt]
  rw [sum_comm,mul_sum,←smul_eq_mul (fast d H s).card,←sum_const]
  apply sum_le_sum
  intro y _
  rw [sum_boole]
  exact many y _ k room

def fraction (b H : ℕ) : ℝ := (unresolved b H).card / (2:ℝ)^b

/-- Average over admissible heights. A constant K suffices when the number of
heights is proportional to the time horizon. -/
theorem average (k : 0 < K) (room : 4*steps (bits s) ≤ K*B.card)
    (big : 2^(6*bits s) ≤ H)
    (good : ∀ b ∈ B, PortResidualDrop.stop (bits s) ≤ b ∧ b ≤ s ∧
      2*steps (bits s) ≤ 2^(b-1)) :
    ((fast d H s).card:ℝ) / 3^s ≤
      4 * (6*(K:ℝ)+1) * steps (bits s) * ((∑ b ∈ B, fraction b H) / B.card) := by
  have p : 0 < B.card := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at room
    unfold steps at room
    omega
  have one (b) (u : b ∈ B) :
      ((kept d H s b K).card:ℝ) ≤
      (steps (bits s)*2 : ℝ) * ((6*K+1)*(3:ℝ)^s) * fraction b H := by
    obtain ⟨l,r,w⟩ := good b u
    unfold fraction
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mpr
    rw [mul_comm _ ((unresolved b H).card:ℝ),←mul_assoc]
    exact_mod_cast (LandingWidth.price (d:=d) (K:=K) l r big w)
  have a : ((fast d H s).card:ℝ) * B.card ≤
      2*∑ b ∈ B, ((kept d H s b K).card:ℝ) := by
    exact_mod_cast (cover (d:=d) (H:=H) k room)
  have c := a.trans (mul_le_mul_of_nonneg_left (sum_le_sum one) (by norm_num))
  rw [←mul_sum] at c
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [c]

#print axioms average
end
end LandingAverage
