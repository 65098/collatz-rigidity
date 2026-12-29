import DensityLanding

namespace LandingBudget
open Finset Clock24 CrossScale FloorVisits OddCharge
noncomputable section

def fee (v b : ℕ) : ℝ := if 2^b < v then (2:ℝ)^b / v else 0
def spent (y t b : ℕ) : ℝ := ∑ i ∈ range t, fee (run y i) b

theorem nonneg (v b : ℕ) : 0 ≤ fee v b := by
  unfold fee
  split <;> positivity

theorem paid (v : ℕ) (B : Finset ℕ) : ∑ b ∈ B, fee v b ≤ 2 := by
  unfold fee
  rw [←sum_filter,←sum_div]
  let S := B.filter fun b => 2^b < v
  change (∑ b ∈ S, (2:ℝ)^b) / v ≤ 2
  rcases S.eq_empty_or_nonempty with e|h
  · simp [e]
  have q : 2^S.max' h < v := (mem_filter.mp (max'_mem S h)).2
  have r : (2:ℝ)^S.max' h < v := by exact_mod_cast q
  apply (div_le_iff₀ (lt_trans (by positivity) r)).mpr
  have sub : S ⊆ range (S.max' h + 1) :=
    fun i I => mem_range.mpr (Nat.lt_succ_of_le (le_max' S i I))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
  linarith

theorem budget (y t : ℕ) (B : Finset ℕ) :
    ∑ b ∈ B, spent y t b ≤ 2*(t:ℝ) := by
  unfold spent
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => paid (run y i) B)).trans
  simp [mul_comm]

theorem estimate (y t b : ℕ) (h : ∀ i<t, 2^b < run y i) :
    (2:ℝ)^b * top y t ≤ 2^b * (base y t:ℝ) + spent y t b * top y t := by
  induction t with
  | zero => simp [spent,top,base,odds,run]
  | succ t ih =>
    have j := ih (fun i l => h i (by omega))
    have u := h t (by omega)
    have pos : 0 < (run y t:ℝ) := by exact_mod_cast (Nat.two_pow_pos b).trans u
    have w : 0 ≤ spent y t b := sum_nonneg fun _ _ => nonneg .. 
    have eq : spent y (t+1) b = spent y t b + (2:ℝ)^b / run y t := by
      simp only [spent,sum_range_succ,fee,if_pos u]
    have p : (2:ℝ)^b / run y t * top y t = 2^b * (2:ℝ)^t := by
      simp only [top,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [eq]
    rcases update y t with ⟨_,a,c⟩|⟨_,a,c⟩
    · rw [a,c,add_mul,p]
      exact j.trans (by linarith [show 0 ≤ (2:ℝ)^b * 2^t by positivity])
    · rw [a,c]
      push_cast
      have v : 0 ≤ ((2:ℝ)^b / run y t) * 2^t := by positivity
      linarith only [j,p,v,mul_nonneg w (show 0 ≤ (2:ℝ)^t by positivity),
        show 0 ≤ (2:ℝ)^b * 2^t by positivity]

theorem line {y z b t K T : ℕ} (h : Landing (2^b) y z t)
    (l : t ≤ T) (u : spent y T b ≤ K) :
    2^t*z ≤ 3^odds y t*y + 2^t*K := by
  have e := estimate y t b h.2.2
  have a : spent y t b ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (range_mono l) (fun _ _ _ => nonneg ..)).trans u
  have g : top y t ≤ 2^t*2^b := by unfold top; rw [h.1]; exact Nat.mul_le_mul_left _ h.2.1
  have r := mul_le_mul a (show (top y t:ℝ) ≤ 2^t * 2^b by exact_mod_cast g)
    (by positivity) (by positivity)
  have p : (top y t:ℝ) ≤ base y t + (2:ℝ)^t*K := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^b)
    linarith only [e,r]
  unfold top base at p
  rw [h.1] at p
  exact_mod_cast p

#print axioms line
#print axioms budget
end
end LandingBudget
