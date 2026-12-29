-- Lean 4.30.0-rc2. Adapted from StripBillRange.rare for actual permanent boundaries.
import ForestFast
import StripBillRange
namespace IslandPortVisitBill
open GuardSourceTower GuardBloomCost SummitResidue Classical PrimitiveRoots
noncomputable section
def inside (S : ℕ → Finset ℕ) (H : ℕ) := ∀ i, ∀ x∈S i, H^2 ≤ i ∧ x∈DepthPool.pool i

theorem rare {S : ℕ → Finset ℕ} {H : ℕ} (p : inside S H) (k N : ℕ) (m : H^2≤N) :
    GuardBloomCost.total (low S k) N ≤ ((k:ℝ)+1)*((tally (Bad (H^2)) (2^(H^2)):ℝ)/2^(H^2)) := by
  let A := Finset.range (2^N)
  let B := A.filter fun y => Bad (H^2) (y%2^(H^2))
  have one (i) (a : i∈Finset.range N) :
      mass (low S k) i * 2^N ≤ ∑ x∈A, if x%2^(i+1)∈low S k i then (1:ℝ) else 0 := by
    have t : i+1≤N := Finset.mem_range.mp a
    have w := lift (S:=low S k i) ((Finset.filter_subset _ _).trans (show S i ⊆ Finset.range (2^(i+1)) from fun x v => fitsPool i (p i x v).2)) t
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(N-(i+1))=2^N/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel t]]
    exact_mod_cast w
  have points (y) (l : y∈A) :
      (∑ i∈Finset.range N, if y%2^(i+1)∈low S k i then (1:ℝ) else 0)
        ≤ if y∈B then (k:ℝ)+1 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    by_cases e : y∈B
    · rw [if_pos e];exact_mod_cast GuardSourceTower.cap S k N y
    rw [if_neg e]
    have z : visits (low S k) N y=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i v
      obtain ⟨j,u⟩ := p i _ (Finset.mem_filter.mp (Finset.mem_filter.mp v).2).1
      have c := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).1).2.1.1.2
      have q := SummitResidue.project (StripIntercept.never (fun w => c.2 (w.mp c.1)) (H^2) (H^2))
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : H^2≤ i+1))] at q
      exact e (Finset.mem_filter.mpr ⟨l,q⟩)
    change ((visits (low S k) N y).card:ℝ)≤0
    simp [z]
  have count : (B.card:ℝ)=2^(N-H^2)*(tally (Bad (H^2)) (2^(H^2)):ℝ) := by
    have eq := AdjacentSmall.repeatCount (Bad (H^2)) (2^(H^2)) (Nat.two_pow_pos _) (2^(N-H^2))
    rw [← pow_add,Nat.sub_add_cancel m] at eq
    rw [← StripLaw.count]
    exact_mod_cast eq
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^N)
  unfold GuardBloomCost.total
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum points).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have z : A.filter (fun x => x∈B)=B := by
    ext x
    exact ⟨fun a => (Finset.mem_filter.mp a).2,fun a =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,a⟩⟩
  rw [z,count,show (2:ℝ)^N=2^(N-H^2)*2^(H^2) by rw [← pow_add,Nat.sub_add_cancel m]]
  exact le_of_eq (by field_simp)


def block (m : ℕ) := Finset.Ico (2^(2*m)) (2^(2*(m+1)))
def cell (S : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (m c j : ℕ) :=
  (S j).filter fun y => j∈block m ∧ f j y=c

theorem each : ∃ C : ℝ, 0≤C ∧ ∀ S : ℕ → Finset ℕ, (∀ j, S j ⊆ DepthPool.pool j) →
    ∀ (f : ℕ → ℕ → ℕ) (m c k : ℕ),
    (∑ j∈block m, mass (low (cell S f m c) k) j) ≤ C*((k:ℝ)+1)/2^m := by
  obtain ⟨C,p,t⟩ := ActiveWalk.allBad
  refine ⟨C,p,fun S sub f m c k => ?_⟩
  have l : (2^m)^2=2^(2*m) := by rw [← pow_mul,mul_comm m]
  have u : inside (cell S f m c) (2^m) := by
    intro i x v
    obtain ⟨b,e,_⟩ := Finset.mem_filter.mp v
    exact ⟨l.symm ▸ (Finset.mem_Ico.mp e).1,sub i b⟩
  have a := rare u k (2^(2*(m+1))) (by rw [l];exact Nat.pow_le_pow_right (by decide) (by omega))
  have b := t (2^m) (Nat.two_pow_pos _)
  rw [Nat.cast_pow,Nat.cast_ofNat] at b
  apply le_trans _ (a.trans ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ v => Finset.mem_range.mpr
      (Finset.mem_Ico.mp v).2) (fun _ _ _ => by unfold mass;positivity)
  rw [le_div_iff₀ (by positivity),mul_comm C]
  rw [mul_assoc,mul_comm _ ((2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left b (by positivity)
#print axioms each
end
end IslandPortVisitBill
