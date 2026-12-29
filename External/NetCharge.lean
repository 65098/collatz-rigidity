import MinDensity
namespace NetCharge
open Finset Classical CrossScale StreamPush StreamEdge StreamCost StreamClock
noncomputable section

def parents (y : ℕ) := (range (2*y+1)).filter fun x => T x = y
def pre (S : Finset ℕ) := S.biUnion parents
def charge (y : ℕ) : ℝ := amount (parents y) - mass y

theorem parent (x y : ℕ) : x ∈ parents y ↔ T x = y := by
  simp only [parents,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by unfold T at h;split at h <;> omega,h⟩⟩

theorem inverse (x : ℕ) (S : Finset ℕ) : x ∈ pre S ↔ T x ∈ S := by
  constructor
  · intro a
    obtain ⟨y,h,b⟩ := mem_biUnion.mp a
    rwa [(parent x y).mp b]
  exact fun a => mem_biUnion.mpr ⟨_,a,(parent x _).mpr rfl⟩

theorem zero : charge 0 = 0 := by
  have e : parents 0 = {0} := by
    ext x
    rw [parent,mem_singleton]
    unfold T;split <;> omega
  simp [charge,e,amount]

theorem account (S : Finset ℕ) :
    ∑ y ∈ S, charge y = amount (pre S) - amount S := by
  have h : (S : Set ℕ).PairwiseDisjoint parents := by
    intro i _ j _ w
    apply disjoint_left.mpr
    intro x a b
    exact w (((parent x i).mp a).symm.trans ((parent x j).mp b))
  unfold charge amount pre
  rw [sum_sub_distrib,sum_biUnion h]

theorem upper {k : ℕ} (p : 1≤k) {S : Finset ℕ} (l : ∀ y ∈ S, 2*2^(4*k) ≤ y) :
    ∑ y ∈ S, charge y ≤ tail k := by
  rw [account,sub_le_iff_le_add']
  apply step p _ (fun x a => (inverse x S).mp a)
  · exact fun y a => lt_of_lt_of_le (by positivity) (l y a)
  intro x a
  have v := l _ ((inverse x S).mp a)
  unfold T at v
  split at v <;> omega

theorem lower {b : ℕ} (l : 8 ≤ b) :
    -TimedStock.C ≤ ∑ y ∈ range (2^(b+1)), charge y := by
  let A := range (2^(b+1))
  have g : A ⊆ pre A ∪ shell b := by
    intro x h
    have u := mem_range.mp h
    by_cases v : 2^b ≤ x
    · exact mem_union_right _ (mem_Ico.mpr ⟨v,u⟩)
    apply mem_union_left
    rw [inverse]
    apply mem_range.mpr
    rw [pow_succ]
    unfold T;split <;> omega
  rw [account]
  change -TimedStock.C ≤ amount (pre A) - amount A
  linarith only [(mono g).trans (join ..),TimedStock.shellCap l (Subset.refl (shell b))]
#print axioms lower
end
end NetCharge
