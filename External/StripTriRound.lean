-- Lean 4.30.0-rc2. A round eliminates whole tables if one forbidden
-- cross-edge occurs. All column triples and all codes are processed at once.
import StripTriReserve
import ForestTriUnique
namespace StripTriRound
open StripTriGraph StripTriPeel StripTriCost StripTriReserve StripGateCore
open ForestTriUnique GuardDualTable Finset Classical
noncomputable section

abbrev ListAt := ℕ → ℕ → Edges
abbrev Family (n : ℕ) := Finset ℕ → (ℕ → Data n) → Prop
variable {n : ℕ}
def passes (Z : ListAt) (S : Finset ℕ) (D : ℕ → Data n) :=
  ∀ i∈S, ∀ j l, (D i).h l<(D i).h j →
    ((D i).z j,(D i).v l)∉Z ((D i).h j) ((D i).h l)

variable (G : Family n) (Z : ListAt)
def pool (h m k : ℕ) (c : Code) :=
  (StripTriGraph.graph n h m k c).filter fun e =>
    ∃ S D, G S D ∧ passes Z S D ∧ Inside S D h m k c e

def credit (h k : ℕ) :=
  ∑ m∈Ioo k h, ∑ c∈codes n, StripTriPeel.cost (lim n h (h-m)) (lim n h (m-k)) (pool G Z h m k c)
def sound := ∀ h k, (Z h k).card + credit G Z h k ≤ bank n h k

theorem start : sound G (fun _ _ => ∅) := by
  intro h k
  simp only [card_empty,zero_add,credit,bank]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => StripTriReserve.mono (filter_subset _ _)

def keep (h m k : ℕ) (c : Code) := Classical.choose
  (reserve (lim n h (h-m)) (lim n h (m-k)) (pool G Z h m k c))
def removed (h m k : ℕ) (c : Code) := pool G Z h m k c \ keep G Z h m k c
theorem spec (h m k c) : keep G Z h m k c ⊆ pool G Z h m k c ∧
    bi (lim n h (h-m)) (lim n h (m-k)) (keep G Z h m k c) ∧
    (removed G Z h m k c).card +
      StripTriPeel.cost (lim n h (h-m)) (lim n h (m-k)) (keep G Z h m k c) ≤
      StripTriPeel.cost (lim n h (h-m)) (lim n h (m-k)) (pool G Z h m k c) :=
  Classical.choose_spec (reserve (lim n h (h-m)) (lim n h (m-k)) (pool G Z h m k c))

def nextList (h k : ℕ) :=
  Z h k ∪ (Ioo k h).biUnion fun m => (codes n).biUnion fun c => removed G Z h m k c

theorem shrinks (h m k : ℕ) (c : Code) :
    pool G (nextList G Z) h m k c ⊆ pool G Z h m k c := by
  intro e t
  obtain ⟨v,S,D,g,p,q⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨v,S,D,g,fun i a j l r b =>
    p i a j l r (mem_union_left _ b),q⟩

theorem step {h m k} (w : m∈Ioo k h) {c} (r : c∈codes n) :
    pool G (nextList G Z) h m k c ⊆ keep G Z h m k c := by
  intro e t
  by_contra fail
  have d : e∈removed G Z h m k c := mem_sdiff.mpr ⟨shrinks G Z h m k c t,fail⟩
  have v : e∈nextList G Z h k := mem_union_right _ (mem_biUnion.mpr ⟨m,w,mem_biUnion.mpr ⟨c,r,d⟩⟩)
  obtain ⟨S,D,_,p,i,u,j,b,l,f,_,g,_,eq⟩ := (mem_filter.mp t).2
  obtain ⟨x,y⟩ := mem_Ioo.mp w
  apply p i u j l (by omega)
  rwa [f,g,eq]

theorem balance (h k) :
    (nextList G Z h k).card + credit G (nextList G Z) h k ≤ (Z h k).card + credit G Z h k := by
  unfold nextList at *
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  rw [add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.add_le_add_right card_biUnion_le _).trans
  rw [credit,credit,← sum_add_distrib]
  apply sum_le_sum
  intro m t
  apply (Nat.add_le_add_right card_biUnion_le _).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c u
  exact (Nat.add_le_add_left (StripTriReserve.mono (step G Z t u)) _).trans
    (spec G Z h m k c).2.2

theorem soundStep (s : sound G Z) : sound G (nextList G Z) :=
  fun h k => (balance G Z h k).trans (s h k)
#print axioms start
#print axioms step
#print axioms balance
#print axioms soundStep
end
end StripTriRound
