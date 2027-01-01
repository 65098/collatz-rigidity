import GuardSourceTower
import IslandLadderLog
namespace B2Budget
open GuardSourceTower Filter Classical
theorem tower {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1))) (k : ℕ) :
    (∑' i, mass (low S k) i) ≤ ((k+1:ℕ):ℝ) := by
  apply le_of_tendsto (paid u k).hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro H
  let A := Finset.range (2^H)
  have b (i) (a : i∈Finset.range H) :
      mass (low S k) i * 2^H ≤ ∑ x∈A, if x%2^(i+1)∈low S k i then (1:ℝ) else 0 := by
    have p : i+1≤H := Finset.mem_range.mp a
    have w := lift (S:=low S k i) ((Finset.filter_subset _ _).trans (u i)) p
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(H-(i+1))=2^H/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel p]]
    exact_mod_cast w
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^H)
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [A,mul_comm,add_mul] : (∑ _x∈A, ((k+1:ℕ):ℝ))≤_)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast cap S k H x

open IslandLadder IslandLadderMass IslandRestart IslandRestartMass PrimitiveRoots GuardRunStack CrossScale Clock24 Real IslandLadderLog
theorem tail (h : ℕ) : rate badAt h ≤ 392 * (1 / ((↑(h+1):ℝ)^3)) := by
  have w : rate badAt h=2*F (h+1) (Fail (step h) h) := by
    unfold rate badAt F
    rw [pow_succ' 2 h,pow_succ' (2:ℝ) h];field_simp
  rw [w]
  apply le_trans (mul_le_mul_of_nonneg_left (allDepth (IslandLadderLog.cap h)) (by norm_num : (0:ℝ)≤2))
  have y : loss h≤98*((h:ℝ)+1)^2 := by
    unfold loss
    have := pow_le_pow_left₀ (by positivity : 0≤6*(h:ℝ)+1)
      (by linarith : 6*(h:ℝ)+1≤7*(h+1:ℝ)) 2
    nlinarith
  apply le_trans (b:=2*(((h:ℝ)+1)*(98*((h:ℝ)+1)^2*(2*(1/((h:ℝ)+1)^6)))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul y
      (mul_le_mul_of_nonneg_left (decay h) (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)) (by positivity)) (by norm_num)
  push_cast
  exact le_of_eq (by field_simp;ring)

#print axioms tower
#print axioms tail
end B2Budget
