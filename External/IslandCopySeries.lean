-- Lean 4.30.0-rc2
import IslandCopyCount
import GuardRunStack
namespace IslandCopySeries
open IslandCopyCount GuardRunStack PrimitiveRoots

theorem pay (h : ℕ) (l : 128≤h) (N : ℕ) :
    (tally (Copy (cut h)) N : ℝ)/2^h ≤ 2*(1/(h:ℝ)^2) := by
  have m : 7≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 7≤n) : 4*(n+1)≤2^n := by
    induction n, e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [Nat.pow_succ];omega
  have f := (u _ m).trans ((Nat.le_log2 (by omega : h≠0)).mp (Nat.le_refl _))
  have g : (h:ℝ)+1≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h))
  have y : (h:ℝ)^2≤(2^(h.log2+1):ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have w : 0<h := by omega
  have c : (tally (Copy (cut h)) N : ℝ)≤
      (((cut h:ℝ)+1)*((cut h:ℝ)+1)*2)*2^(cut h) := by
    exact_mod_cast IslandCopyCount.count (cut h) N
  have d : (cut h:ℝ)+1≤2^(h.log2+1) := by
    apply le_trans _ g
    exact_mod_cast Nat.add_le_add_right (Nat.sub_le h _) 1
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((2^(h.log2+1):ℝ)*2^(h.log2+1)*2)*2^(cut h)*(2^(h.log2+1))^2 := by
      apply mul_le_mul (c.trans _) y (by positivity) (by positivity)
      gcongr
    _ = 2*(2:ℝ)^(cut h+4*(h.log2+1)) := by rw [pow_add (2:ℝ) (cut h),Nat.mul_comm 4,pow_mul];ring
    _ = _ := by rw [show cut h+4*(h.log2+1)=h by unfold cut;omega]

theorem finite (N : ℕ → ℕ) :
    Summable (fun h => (tally (Copy (cut h)) (N h) : ℝ)/2^h) := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (2:ℝ)
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ ((summable_nat_add_iff 128).mpr a)
  exact fun i => pay (i+128) (by omega) _
#print axioms finite
end IslandCopySeries

namespace IslandCopySeries
open IslandCopyCount GuardRunStack PrimitiveRoots Classical WordCover

theorem retain (P : ℕ → ℕ → Prop) (s : ¬Summable (rate P)) :
    ¬Summable (rate (fun h y => P h y ∧ ¬ Copy (cut h) y)) := by
  intro t
  apply s
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _
    (t.add (finite (fun h => 2*2^h)))
  intro h
  unfold rate
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  generalize 2*2^h=n
  unfold tally
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [OddCharge.bill,OddCharge.bill,OddCharge.bill]
    by_cases a : P h n <;> by_cases b : Copy (cut h) n <;> simp [bit,a,b] at ih ⊢ <;> omega
#print axioms retain
end IslandCopySeries
