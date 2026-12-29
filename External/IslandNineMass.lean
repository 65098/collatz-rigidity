-- External Lean 4.30.0-rc2. No counterexample hypothesis. No colour assertions.
import IslandNine
import GuardArmRange
import Mathlib.Analysis.PSeries
namespace IslandNineMass
open IslandNine GuardArmWalk GuardRunStack GateTest Clock24 CrossScale PrimitiveRoots
open Classical WordCover AdjacentSmall
noncomputable section
def score (t h : ℕ) := 1-D 0 t h
def P (h t : ℕ) := 2^h≤t ∧ t%256=29 ∧ 0<score t h

theorem mean (s : ℕ) :
    (∑ i ∈ Finset.range (2^s), score (x i) (s+8)) = (2:ℝ)^s := by
  induction s with
  | zero =>
    simp only [Nat.zero_add,pow_zero,Finset.sum_range_one,score,D,od,Nat.add_zero,
      (row 0).1.2,(row 0).2.1.2]
    norm_num
  | succ s ih =>
    have p (i : ℕ) :
        score (x i) (s+1+8)+score (x (2^s+i)) (s+1+8)=2*score (x i) (s+8) := by
      have a := GuardArmWalk.flip 0 (x i) (s+8)
      have b := GuardArmWalk.lift 0 (x i) (s+8) 1
      rw [mul_one] at b
      rw [show x (2^s+i)=x i+2^(s+8) by unfold x;rw [pow_add];omega,
        show s+1+8=s+8+1 by omega]
      unfold inc at a
      unfold score
      linarith
    rw [pow_succ, mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    simp_rw [p]
    rw [← Finset.mul_sum,ih,pow_succ']
theorem size (t h : ℕ) : score t h ≤ (h:ℝ)+1 := by
  have z (n : ℕ) : odds (2*t+1) n ≤ n := by
    induction n with
    | zero => simp [odds]
    | succ n ih => rw [odds];omega
  have b : (odds (2*t+1) (h+1) : ℝ)≤h+1 := by exact_mod_cast z (h+1)
  unfold score D od
  linarith [Nat.cast_nonneg (α:=ℝ) (odds (2*t+0) (h+1))]

theorem lower (s : ℕ) : 1/((s:ℝ)+9) ≤ 256*rate P (s+8) := by
  let F := fun i => 0<score (x i) (s+8)
  have m : (2:ℝ)^s ≤ ((s:ℝ)+9)*tally F (2^s) := by
    rw [GuardArmWalk.asSum,Finset.mul_sum,← mean s]
    apply Finset.sum_le_sum
    intro i _
    have a := size (x i) (s+8)
    push_cast at a
    by_cases p : F i
    · simp only [bit,if_pos p,Nat.cast_one,mul_one];linarith
    simp only [bit,if_neg p,Nat.cast_zero,mul_zero]
    exact le_of_not_gt p
  have count : tally F (2^s)≤tally (P (s+8)) (2*2^(s+8)) := by
    rw [← Nat.one_mul (tally (P _) _)]
    apply sumCover _ _ (fun t i => t=x i+2^(s+8))
    · intro i l f
      have a := GuardArmWalk.lift 0 (x i) (s+8) 1
      rw [mul_one] at a
      refine ⟨x i+2^(s+8),?_,⟨by omega,?_,?_⟩,rfl⟩
      · unfold x;rw [pow_add];omega
      · unfold x;rw [pow_add];omega
      · unfold score;rw [a];exact f
    intro t _ _
    apply FloorUnion.cover _ (fun _ i => t=x i+2^(s+8))
    · exact fun i _ f => ⟨0,by decide,f⟩
    intro _ _ i _ j _ a b
    unfold x at a b;omega
  have v := m.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (by positivity))
  unfold rate
  rw [pow_add (2:ℝ)]
  field_simp
  linarith

theorem diverge : ¬Summable (rate P) := by
  intro s
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 9).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ (((summable_nat_add_iff 8).mpr s).mul_left 256)
  intro i
  simp only [Nat.cast_add,Nat.cast_ofNat]
  exact lower i
#print axioms diverge
end
end IslandNineMass
