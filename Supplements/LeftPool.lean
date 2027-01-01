import GuardClockPool
import GridSpread
namespace LeftPool
open GateTest GuardArmStrip ExitRecord PrimitiveRoots OddCharge WordCover Classical
open GuardRunStack GuardClockWall StripPartition GuardClockPool

theorem crude (h : ℕ) : row h ≤ 1 := by
  have e : tally (fun x => 2^h≤x ∧ screen 1 x) (2*2^h)≤2^h := by
    apply FloorUnion.cover _ (fun j i => j+2^h=i)
    · intro i b p
      exact ⟨i-2^h,by omega, Nat.sub_add_cancel p.1⟩
    · intro _ _ _ _ _ _ x y;omega
  unfold row
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast e

theorem atHeight (h k : ℕ) (p : k+1≤h) :
    row h ≤ (tally (SummitResidue.Bad k) (2^k):ℝ)/2^k := by
  have a : tally (fun x => 2^h≤x ∧ screen 1 x) (2*2^h) ≤
      2^(h-k)*tally (SummitResidue.Bad k) (2^k) := by
    rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(h-k)),← pow_add,
        Nat.sub_add_cancel (by omega),two_mul,GridSpread.tallySum,GridSpread.tallySum,Finset.sum_range_add]
    conv =>
      lhs; lhs
      equals 0 =>
        apply Finset.sum_eq_zero
        intro i I
        exact if_neg (fun g => (not_le_of_gt (Finset.mem_range.mp I)) g.1)
    rw [zero_add]
    apply Finset.sum_le_sum
    intro i _
    split
    · rename_i e
      have m := lateActive (by decide : 1≤1)
        (le_trans (Nat.pow_le_pow_right (by decide : 0<2) p) e.1) e.2
      have d : 2^k ∣ (2:ℕ)^h := pow_dvd_pow _ (by omega)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d, zero_add, Nat.mod_mod] at m
      rw [if_pos m]
    · exact Nat.zero_le _
  unfold row
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity))
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),mul_comm]

#print axioms crude
#print axioms atHeight
theorem layers : ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, (∑ h ∈ Finset.range (k^2+1), row h) ≤ 1+C*k := by
  obtain ⟨D,d,b⟩ := ActiveWalk.allBad
  refine ⟨2+2*D,by linarith,?_⟩
  intro k
  induction k with
  | zero =>
    change (∑ h ∈ Finset.range (0^2+1),row h)≤_
    simpa using crude 0
  | succ k ih =>
    have cap (i : ℕ) : ((k:ℝ)+1)*row (k^2+1+i)≤1+D := by
      by_cases z : k=0
      · subst k;push_cast;linarith [crude (1+i)]
      have u := mul_le_mul_of_nonneg_left (atHeight (k^2+1+i) (k^2) (by omega))
        (Nat.cast_nonneg (α:=ℝ) k)
      have g := b k (by omega)
      linarith [crude (k^2+1+i)]
    have aux : ∑ i ∈ Finset.range (2*k+1),row (k^2+1+i)≤2+2*D := by
      apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)+1 by positivity)
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum (s:=Finset.range (2*k+1)) (fun i _ => cap i))
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    change (∑ h ∈ Finset.range ((k+1)^2+1), row h) ≤ _
    rw [show (k+1)^2+1=k^2+1+(2*k+1) by ring,Finset.sum_range_add,Nat.cast_succ]
    change (∑ h ∈ Finset.range (k^2+1), row h)≤_ at ih
    linarith


#print axioms layers
end LeftPool
