-- Lean 4.30.0-rc2. No common hit schedule is required.
import IslandPortRatioChoice
namespace IslandPortRatioPredict
open IslandPortRatioTree IslandPortRatioFork IslandPortRatioReduced Finset Classical
noncomputable section
def success (x t : ℕ) := ∃ k, 1≤k ∧ ¬2^k ∣ gap x t ∧ hit k x t
def count (I H x : ℕ) := ((Ico I H).filter (success x)).card
theorem predict {x y t : ℕ} (a : success x t) (b : success y t)
    (e : x%2^t=y%2^t) : x%2^(t+1)=y%2^(t+1) := by
  by_contra f
  obtain ⟨k,l,v,h⟩ := a
  obtain ⟨j,m,u,g⟩ := b
  rcases le_total k j with z|z
  · exact v (fork l e f h (dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ z)) g))
  exact u (fork m e.symm (Ne.symm f) g (dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ z)) h))

theorem step {I H : ℕ} (l : I<H) (x : ℕ) :
    count I H x=count (I+1) H x + if success x I then 1 else 0 := by
  have e : Ico I H=insert I (Ico (I+1) H) := by ext;simp;omega
  unfold count
  rw [e,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  simp

theorem tree {H : ℕ} (w : ℕ) (p : 1≤w) {I : ℕ} (l : I≤H) :
    ∀ A : Finset ℕ, A ⊆ range (2^H) → (∀ x∈A, ∀ y∈A, x%2^I=y%2^I) →
      (∑ x∈A, w^count I H x)≤(w+1)^(H-I) := by
  induction l using Nat.decreasingInduction with
  | self =>
    intro A s h
    have k : A.card≤1 := by
      apply card_le_one.mpr
      intro x a y b
      simpa only [Nat.mod_eq_of_lt (mem_range.mp (s a)),Nat.mod_eq_of_lt (mem_range.mp (s b))]
        using h x a y b
    simpa [count] using k
  | of_succ i t ih =>
    intro A s h
    obtain ⟨u,g⟩ : ∃ u, ∀ x∈A, success x i → x%2^(i+1)=u := by
      by_cases a : ∃ x∈A, success x i
      · obtain ⟨x,b,c⟩ := a
        exact ⟨_,fun y d f => predict f c (h y d x b)⟩
      exact ⟨0,fun x b c => False.elim (a ⟨x,b,c⟩)⟩
    -- Choose a real child if the successful child set is empty.
    by_cases E : A.Nonempty
    · obtain ⟨z,b,v⟩ : ∃ z∈A, ∀ x∈A, success x i → x%2^(i+1)=z%2^(i+1) := by
        by_cases a : ∃ x∈A, success x i
        · obtain ⟨x,b,c⟩ := a
          exact ⟨x,b,fun y d f => (g y d f).trans (g x b c).symm⟩
        obtain ⟨x,b⟩ := E
        exact ⟨x,b,fun y d f => False.elim (a ⟨y,d,f⟩)⟩
      let P := fun x : ℕ => x%2^(i+1)=z%2^(i+1)
      have q := ih (A.filter P) ((filter_subset _ _).trans s)
        (fun _ a _ c => (mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)
      have r : ∀ x∈A.filter (fun x => ¬P x),∀ y∈A.filter (fun x => ¬P x),
          x%2^(i+1)=y%2^(i+1) := by
        have diff {x} (a : x∈A.filter (fun x => ¬P x)) : x/2^i%2≠z/2^i%2 := by
          intro m
          exact (mem_filter.mp a).2 (by unfold P;rw [pow_succ,Nat.mod_mul,h x (mem_filter.mp a).1 z b,m,Nat.mod_mul])
        intro x a y c
        have e := diff a
        have f := diff c
        have m : x/2^i%2=y/2^i%2 := by omega
        rw [pow_succ,Nat.mod_mul,h x (mem_filter.mp a).1 y (mem_filter.mp c).1,m,Nat.mod_mul]
      have j := ih _ ((filter_subset _ _).trans s) r
      rw [← sum_filter_add_sum_filter_not A P,show H-i=H-(i+1)+1 by omega,pow_succ' (w+1),add_mul,one_mul]
      apply Nat.add_le_add _ _
      · apply le_trans _ (Nat.mul_le_mul_left w q)
        rw [mul_sum]
        apply sum_le_sum
        intro x _
        rw [step t,pow_add,mul_comm]
        exact Nat.mul_le_mul_right _ (by split <;> simp [p])
      apply le_trans _ j
      apply sum_le_sum
      intro x m
      obtain ⟨d,e⟩ := mem_filter.mp m
      have no : ¬success x i := fun f => e (v x d f)
      rw [step t,if_neg no,add_zero]
    simp [not_nonempty_iff_eq_empty.mp E]
#print axioms tree
end
end IslandPortRatioPredict
