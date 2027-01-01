import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
namespace Q3Column
open Finset

def base (k : ℕ) := ∑ i ∈ range k, i
theorem succ (k : ℕ) : base (k+1) = base k + k := by simp [base,sum_range_succ]
theorem upper (h k : ℕ) (a : Finset ℕ) (hs : a ⊆ range h) (hc : a.card = k) :
    base k ≤ ∑ i ∈ a, i ∧ (∑ i ∈ a, i) ≤ base k + k*(h-k) := by
  induction h generalizing k a with
  | zero =>
    simp at hs
    subst a
    simp at hc
    subst k
    simp [base]
  | succ h ih =>
    rw [range_add_one] at hs
    by_cases p : h ∈ a
    · have s : a.erase h ⊆ range h := by
        intro i hi
        obtain ⟨n,m⟩ := mem_erase.mp hi
        exact (mem_insert.mp (hs m)).resolve_left n
      obtain _|k := k
      · have := card_pos.mpr ⟨_,p⟩
        omega
      have c : (a.erase h).card = k := by rw [card_erase_of_mem p,hc]; omega
      obtain ⟨l,u⟩ := ih k _ s c
      have t := card_le_card s
      rw [c,card_range] at t
      have e := sum_erase_add _ (fun i : ℕ => i) p
      rw [succ, Nat.add_sub_add_right]
      simp only at e
      constructor
      · omega
      · rw [Nat.add_mul,one_mul]
        omega
    · have s : a ⊆ range h := fun i hi => (mem_insert.mp (hs hi)).resolve_left
        (by intro e; subst i; contradiction)
      obtain ⟨l,u⟩ := ih k a s hc
      exact ⟨l,u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _)⟩

theorem attain (h k : ℕ) (hk : k ≤ h) (t : ℕ) (ht : t ≤ k*(h-k)) :
    ∃ a : Finset ℕ, a ⊆ range h ∧ a.card = k ∧ (∑ i ∈ a, i) = base k + t := by
  induction h generalizing k t with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp at ht
    exact ⟨∅, by simp [base,ht]⟩
  | succ h ih =>
    obtain _|k := k
    · simp at ht
      exact ⟨∅,by simp [base,ht]⟩
    rw [Nat.add_sub_add_right,Nat.add_mul,one_mul] at ht
    by_cases p : h-k ≤ t
    · obtain ⟨a,s,c,e⟩ := ih k (by omega) (t-(h-k)) (by omega)
      have n : h ∉ a := fun m => by simpa using s m
      refine ⟨insert h a, by rw [range_add_one]; exact insert_subset_insert h s, ?_, ?_⟩
      · rw [card_insert_of_notMem n,c]
      · rw [sum_insert n,e,succ]
        omega
    · have l : k+1 ≤ h := by omega
      have b : t ≤ (k+1)*(h-(k+1)) := by
        have := Nat.le_mul_of_pos_left (h-(k+1)) (show 0<k+1 by omega)
        omega
      obtain ⟨a,s,c,e⟩ := ih (k+1) l t b
      exact ⟨a,s.trans (range_mono (by omega)),c,e⟩
end Q3Column
#print axioms Q3Column.attain
#print axioms Q3Column.upper
