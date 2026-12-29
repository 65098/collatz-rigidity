-- Lean 4.30.0-rc2. Shared-source mean width and exact signed intercept.
import IslandPortAverage
import IslandPortPhase
namespace IslandPortMean
open IslandPortAverage IslandRestart IslandPortPhase OddCharge CrossScale Clock24
open Classical
noncomputable section

theorem basic (x d t : ℕ) :
    (run x t:ℝ)=scale d x t*((x:ℝ)/2^d+err x d t) := by
  unfold scale err top base
  push_cast
  field_simp
  ring

theorem intercept (x d i j : ℕ) :
    (run (x+1) j:ℝ)-factor d x i j*run x i =
    scale d (x+1) j*(1/2^d+err (x+1) d j-err x d i) := by
  rw [basic (x+1) d j,basic x d i]
  unfold factor
  have w : scale d x i≠0 := by unfold scale;positivity
  rw [← mul_assoc,div_mul_cancel₀ _ w]
  push_cast;ring

def Good (x d i j : ℕ) := err x d i + err (x+1) d j ≤ 384

theorem narrow {x d i j : ℕ} (p : Good x d i j) (f : First d (x+1) j) :
    |(run (x+1) j:ℝ)-factor d x i j*run x i|≤385 := by
  rw [intercept,abs_mul,abs_of_pos (by unfold scale;positivity : 0<scale d (x+1) j)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (size f).2)
  have a := pos x d i
  have b := pos (x+1) d j
  have q : (1:ℝ)/2^d≤1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  unfold Good at p
  rw [abs_le];constructor <;> linarith [show (0:ℝ)<1/2^d by positivity]

theorem count {x h M : ℕ} {T U : ℕ → ℕ} (p : Path x M T) (q : Path (x+1) M U)
    (t : T M≤6*h) (u : U M≤6*h) :
    16*((Finset.range M).filter fun d => ¬Good x d (T d) (U d)).card≤h := by
  let I := (Finset.range M).filter fun d => ¬Good x d (T d) (U d)
  have r : (∑ _d ∈ I,(384:ℝ))≤∑ d ∈ Finset.range M, (err x d (T d)+err (x+1) d (U d)) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ Finset.range M from Finset.filter_subset _ _)
      (fun i _ _ => add_nonneg (pos _ _ _) (pos _ _ _)))
    apply Finset.sum_le_sum
    intro i l
    exact (lt_of_not_ge (Finset.mem_filter.mp l).2).le
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at r
  have a : (T M:ℝ)≤6*h := by exact_mod_cast t
  have b : (U M:ℝ)≤6*h := by exact_mod_cast u
  change 16*I.card≤h
  have l1 := pos x M (T M)
  have l2 := pos (x+1) M (U M)
  exact_mod_cast (by linarith [IslandPortAverage.sum p,IslandPortAverage.sum q] : 16*(I.card:ℝ)≤h)

theorem band {x h : ℕ} {T U : ℕ → ℕ} (p : Path x (h/2) T) (q : Path (x+1) (h/2) U)
    (t : T (h/2)≤6*h) (u : U (h/2)≤6*h) :
    h≤8*((Finset.Ico (h/4) (h/2)).filter fun d => Good x d (T d) (U d)).card+8 := by
  have b := count p q t u
  have a := Finset.card_filter_add_card_filter_not
    (s:=Finset.Ico (h/4) (h/2)) (fun d => Good x d (T d) (U d))
  rw [Nat.card_Ico] at a
  have z : Finset.Ico (h/4) (h/2) ⊆ Finset.range (h/2) :=
    fun _ g => Finset.mem_range.mpr (Finset.mem_Ico.mp g).2
  have := Finset.card_le_card (Finset.filter_subset_filter (fun d => ¬Good x d (T d) (U d)) z)
  omega
#print axioms band
#print axioms narrow
end
end IslandPortMean
