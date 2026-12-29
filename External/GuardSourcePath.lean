-- Lean 4.30.0-rc2. One PathBudget across all shells of the same visit rank.
import GuardSourceTower
import PathBudget
namespace GuardSourcePath
open GuardSourceTower LockGoal Classical
noncomputable section

def row (k h : ℕ) := (core h).filter fun x => (visits core h x).card=k
def len (x : ℕ) := x.log2+1
def Marks (k : ℕ) (F : ℕ → Finset ℕ) :=
  ∀ h, ∀ x∈row k h, F x⊆Finset.range (h+1) ∧
    ∀ i∈F x, ∀ j, ∀ y∈row k j, i≤j → x%2^i=y%2^i → x%2^(i+1)=y%2^(i+1)

theorem size {x k h : ℕ} (a : x∈row k h) : len x=h+1 ∧ x<2^(h+1) := by
  obtain ⟨l,w⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1
  have u : x<2^(h+1) := by rw [pow_succ'];exact Finset.mem_range.mp l
  have v : 2^h≤x := w.1.1.1
  exact ⟨congrArg Nat.succ ((Nat.log2_eq_iff ((Nat.two_pow_pos h).trans_le v).ne').mpr ⟨v,u⟩),u⟩

theorem apart {k h j x y : ℕ} (a : x∈row k h) (b : y∈row k j)
    (l : h<j) (e : y%2^(h+1)=x) : False := by
  have s : visits core h x ⊂ visits core j y := by
    constructor
    · intro i u
      obtain ⟨v,w⟩ := Finset.mem_filter.mp u
      have q := Finset.mem_range.mp v
      rw [← e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ q.le))] at w
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (q.trans l),w⟩
    intro n
    have f : h∈visits core j y := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,
      by rw [e];exact (Finset.mem_filter.mp a).1⟩
    exact lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp (n f)).1)
  have g := Finset.card_lt_card s
  rw [(Finset.mem_filter.mp a).2,(Finset.mem_filter.mp b).2] at g
  exact lt_irrefl _ g

theorem shorter {k h j x y i : ℕ} (a : x∈row k h) (b : y∈row k j)
    (l : h < i) (e : x%2^i=y%2^i) : x=y := by
  have u := (size a).2
  by_cases q : h<j
  · have w := congrArg (·%2^(h+1)) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),Nat.mod_eq_of_lt u] at w
    exact (apart a b q w.symm).elim
  rw [Nat.mod_eq_of_lt (u.trans_le (Nat.pow_le_pow_right (by decide) l)),
    Nat.mod_eq_of_lt ((size b).2.trans_le (Nat.pow_le_pow_right (by decide)
      (show j+1≤ i by omega)))] at e
  exact e

theorem budget {k : ℕ} {F : ℕ → Finset ℕ} (p : Marks k F) (H : ℕ) :
    (∑ h∈Finset.range H, ∑ x∈row k h, 2^((F x).card+(H-(h+1)))) ≤ 2^H := by
  let A := (Finset.range H).biUnion (row k)
  let G := fun x => F x ∪ Finset.Ico (len x) H
  have d : Set.PairwiseDisjoint (↑(Finset.range H)) (row k) := by
    intro h _ j _ n
    exact Finset.disjoint_left.mpr fun x a b => n (Nat.succ.inj ((size a).1.symm.trans (size b).1))
  have u : A ⊆ Finset.range (2^H) := by
    intro x a
    obtain ⟨h,l,v⟩ := Finset.mem_biUnion.mp a
    exact Finset.mem_range.mpr ((size v).2.trans_le (Nat.pow_le_pow_right (by decide)
      (show h+1≤H from Finset.mem_range.mp l)))
  have v : ∀ x∈A, G x⊆Finset.range H := by
    intro x a i w
    obtain ⟨h,l,b⟩ := Finset.mem_biUnion.mp a
    rcases Finset.mem_union.mp w with f|f
    · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ((p h x b).1 f))
        (show h+1≤H from Finset.mem_range.mp l))
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp f).2
  have m : ∀ x∈A, ∀ i∈G x, ∀ y∈A, x%2^i=y%2^i → x%2^(i+1)=y%2^(i+1) := by
    intro x a i w y b e
    obtain ⟨h,_,r⟩ := Finset.mem_biUnion.mp a
    obtain ⟨j,_,s⟩ := Finset.mem_biUnion.mp b
    by_cases q : j < i
    · rw [shorter s r q e.symm]
    rcases Finset.mem_union.mp w with f|f
    · exact (p h x r).2 i f j y s (by omega) e
    have l := (Finset.mem_Ico.mp f).1
    rw [(size r).1] at l
    rw [shorter r s l e]
  have z := PathBudget.bound u v m
  unfold A at z
  rw [Finset.sum_biUnion d] at z
  apply le_trans _ z
  apply Finset.sum_le_sum
  intro h _
  apply Finset.sum_le_sum
  intro x b
  have l : Disjoint (F x) (Finset.Ico (len x) H) := by
    apply Finset.disjoint_left.mpr
    intro i a f
    have t := (Finset.mem_Ico.mp f).1
    rw [(size b).1] at t
    exact (Finset.mem_range.mp ((p h x b).1 a)).not_ge t
  unfold G
  rw [Finset.card_union_of_disjoint l,Nat.card_Ico,(size b).1]
#print axioms apart
#print axioms budget
end
end GuardSourcePath
