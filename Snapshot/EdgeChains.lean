import BoundaryDescent

namespace EdgeChains
open BoundaryDescent

def Down (n j : Nat) : Prop :=
  (∃ k, n = 4*k ∧ j = 3*k) ∨ (∃ k, n = 8*k+3 ∧ j = 3*k+1)

theorem unique_child {n m j : Nat} (h : Down n j) (g : Down m j) : n = m := by
  rcases h with ⟨k, hk, hj⟩ | ⟨k, hk, hj⟩ <;>
    rcases g with ⟨l, hl, hi⟩ | ⟨l, hl, hi⟩ <;> omega

theorem unique_parent {n i j : Nat} (h : Down n i) (g : Down n j) : i = j := by
  rcases h with ⟨k, hk, hj⟩ | ⟨k, hk, hj⟩ <;>
    rcases g with ⟨l, hl, hi⟩ | ⟨l, hl, hi⟩ <;> omega

theorem ratio {n j : Nat} (p : 0 < n) (h : Down n j) :
    0 < j ∧ j < n ∧ 4*j ≤ 3*n := by
  rcases h with ⟨k, hk, hj⟩ | ⟨k, hk, hj⟩ <;> omega

theorem root_iff (n : Nat) : (¬ ∃ j, Down n j) ↔
    n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  constructor
  · intro h
    have a : n ≠ 4*(n/4) := fun e => h ⟨_, Or.inl ⟨_, e, rfl⟩⟩
    have b : n ≠ 8*(n/8)+3 := fun e => h ⟨_, Or.inr ⟨_, e, rfl⟩⟩
    omega
  · rintro r ⟨j, ⟨k, hk, hj⟩ | ⟨k, hk, hj⟩⟩ <;> omega

theorem preserve {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n) (odd : ∀ n, f (2*n+1) = f (3*n+2))
    {n j : Nat} (h : Down n j) : Edge f n ↔ Edge f j := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact shrink_four f even odd k
  · exact shrink_eight f even odd k

#print axioms unique_child
#print axioms unique_parent
#print axioms ratio
#print axioms root_iff
#print axioms preserve
end EdgeChains
