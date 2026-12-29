-- Lean 4.30.0-rc2. Total additive error and strict separation at unequal odd counts.
import GuardLinkBothBias
namespace GuardLinkBothLoss
open Clock24 CrossScale Finset OddCharge
theorem shift (x B : ℕ) : loss (x+2^B) B=loss x B := by
  have h := DeepFork.shadow x 1 B
  simp only [mul_one] at h
  unfold loss top base
  rw [h.1,h.2,mul_add,mul_add,mul_comm (2^B) (3^odds x B)];omega

theorem pair (x B : ℕ) : loss x (B+1)+loss (x+2^B) (B+1)=4*loss x B+2^B := by
  have h := DeepFork.shadow x 1 B
  simp only [mul_one] at h
  obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x B)
  rw [exactLoss,exactLoss (x+2^B),shift,h.2]
  split_ifs <;>omega

theorem total (B : ℕ) : (∑ x∈range (2^B),loss x B)≤2^B*2^B*B := by
  induction B with
  | zero => simp [loss,top,base,odds,run]
  | succ B ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib]
    simp_rw [add_comm (2^B) _,pair]
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul]
    nlinarith only [ih,Nat.zero_le (2^B*2^B)]

theorem strict (x B : ℕ) : loss x B<2^B*3^odds x B := by
  induction B with
  | zero => simp [loss,top,base,odds,run]
  | succ i ih =>
    have v : 2^i≤2^i*3^odds x i := Nat.le_mul_of_pos_right _ (by positivity)
    rw [exactLoss,odds,pow_succ 2]
    split
    · rename_i h;rw [h,add_zero];linarith
    · rw [show run x i%2=1 by omega,pow_succ];linarith

theorem shell {B x : ℕ} (p : x<2^B) :
    3^odds x B ≤ run (x+2^B) B ∧ run (x+2^B) B<3^odds x B*3 := by
  have h := DeepFork.shadow x 1 B
  simp only [mul_one] at h
  have u : run x B < 2*3^odds x B := by
    have g := strict x B
    unfold loss top base at g
    apply Nat.lt_of_mul_lt_mul_left (a:=2^B)
    have w : 2^B*run x B≤3^odds x B*x+(2^B*run x B-3^odds x B*x) := by omega
    linarith only [g,w,Nat.mul_le_mul_left (3^odds x B) p.le]
  rw [h.2];omega
#print axioms total
#print axioms shell
end GuardLinkBothLoss
