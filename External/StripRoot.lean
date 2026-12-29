-- Uniform square-root bound on the strip ledger, without any exit coverage.
import ExitStrip
namespace StripRoot
open GateTest GuardArmStrip ExitRecord PrimitiveRoots OddCharge WordCover Classical
noncomputable section
def row (T L h : ℕ) :=
  (tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h):ℝ)/2^h
theorem monotone (T L : ℕ) {i j : ℕ} (l : i≤j) :
    mass T L i ≤ mass T L j := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) (fun _ _ _ => by positivity)
theorem crude (T L h : ℕ) : row T L h ≤ 2 := by
  have e : tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h)≤2*2^h := by
    apply FloorUnion.cover _ (fun j i => j=i)
    · exact fun i b _ => ⟨_,b,rfl⟩
    · intro _ _ _ _ _ _ x y;omega
  unfold row;rw [div_le_iff₀ (by positivity)]
  exact_mod_cast e

theorem atHeight (T L h k : ℕ) (p : k+1≤h) :
    row T L h ≤ 2*((tally (SummitResidue.Bad k) (2^k):ℝ)/2^k) := by
  have a : tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h) ≤
      2^(h+1-k)*tally (SummitResidue.Bad k) (2^k) := by
    rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(h+1-k)),← pow_add,
        Nat.sub_add_cancel (by omega),pow_succ']
    apply HubVariance.mono
    intro i _
    by_cases e : 2^h≤ i ∧ Strip T L i
    · have z := lateActive (by decide : 1≤1)
        (le_trans (Nat.pow_le_pow_right (by decide : 0<2) p) e.1)
        (Or.inr ⟨T,L,e.2⟩)
      simp [bit,e,z]
    · simp [bit,e]
  unfold row
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity))
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),pow_succ']
  exact le_of_eq (by ring)

theorem layers : ∃ C : ℝ, 0≤C ∧ ∀ T L k : ℕ, mass T L (k^2+1) ≤ 2+C*k := by
  obtain ⟨D,d,b⟩ := ActiveWalk.allBad
  refine ⟨4+8*D,by linarith,?_⟩
  intro T L k
  induction k with
  | zero =>
    change (∑ h ∈ Finset.range (0^2+1),row T L h)≤_
    simpa using crude T L 0
  | succ k ih =>
    have cap (i : ℕ) : ((k:ℝ)+1)*row T L (k^2+1+i)≤2+4*D := by
      by_cases z : k=0
      · subst k;push_cast;linarith [crude T L (1+i)]
      have u := mul_le_mul_of_nonneg_left (atHeight T L (k^2+1+i) (k^2) (by omega))
        (Nat.cast_nonneg (α:=ℝ) k)
      have g := b k (by omega)
      linarith [crude T L (k^2+1+i)]
    have aux : ∑ i ∈ Finset.range (2*k+1),row T L (k^2+1+i)≤4+8*D := by
      apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)+1 by positivity)
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum (s:=Finset.range (2*k+1)) (fun i _ => cap i))
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    change (∑ h ∈ Finset.range ((k+1)^2+1), row T L h) ≤ _
    rw [show (k+1)^2+1=k^2+1+(2*k+1) by ring,Finset.sum_range_add,Nat.cast_succ]
    change (∑ h ∈ Finset.range (k^2+1), row T L h)≤_ at ih
    linarith

theorem allTimes : ∃ C : ℝ, 0≤C ∧ ∀ T L : ℕ,
    total T L ≤ 2+C*((T+1).sqrt+1:ℝ) := by
  obtain ⟨C,p,g⟩ := layers
  refine ⟨C,p,fun T L => ?_⟩
  have a : T+1<((T+1).sqrt+1)*((T+1).sqrt+1) := Nat.lt_succ_sqrt (T+1)
  apply le_trans (monotone T L (by rw [pow_two];omega : T+2≤((T+1).sqrt+1)^2+1))
  simpa using g T L ((T+1).sqrt+1)

#print axioms layers
#print axioms allTimes
end
end StripRoot
