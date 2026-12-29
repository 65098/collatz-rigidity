-- Lean 4.30.0-rc2. Minimize the total surviving edge count subject to
-- the per-(h,k) budget including unspent credit. No transfinite assumption.
import StripTriRound
namespace StripTriClosed
open StripTriGraph StripTriPeel StripTriCost StripTriReserve StripTriRound
open ForestGateUniversal Finset Classical
noncomputable section
variable {n : ℕ}
def levels (n : ℕ) := Icc ((n+1)^6+1) ((n+2)^6)
def score (G : Family n) (Z : ListAt) :=
  ∑ h∈levels n, ∑ k∈levels n, ∑ m∈Ioo k h, ∑ c∈codes n, (pool G Z h m k c).card
def closed (G : Family n) (Z : ListAt) :=
  ∀ h, InBlock h n → ∀ k, InBlock k n → ∀ m∈Ioo k h, ∀ c∈codes n,
    bi (lim n h (h-m)) (lim n h (m-k)) (pool G Z h m k c)

theorem minimize (G : Family n) :
    ∃ Z, sound G Z ∧ ∀ W, sound G W → score G Z≤score G W := by
  let P := fun m => ∃ Z, sound G Z ∧ score G Z=m
  have ex : ∃ m, P m := ⟨_,_,start G,rfl⟩
  obtain ⟨Z,b,e⟩ := Nat.find_spec ex
  refine ⟨Z,b,fun W h => ?_⟩
  rw [e]
  exact Nat.find_min' ex ⟨W,h,rfl⟩

theorem tight {G : Family n} {Z : ListAt} (b : sound G Z)
    (a : ∀ W, sound G W → score G Z≤score G W) : closed G Z := by
  intro h p k q m r c t
  have sub := step G Z r t
  have g := spec G Z h m k c
  suffices v : pool G Z h m k c = keep G Z h m k c by rw [v];exact g.2.1
  apply Eq.symm
  by_contra f
  have x := card_lt_card (show keep G Z h m k c ⊂ pool G Z h m k c from
    ⟨g.1,fun e => f (Subset.antisymm g.1 e)⟩)
  have v := (card_le_card sub).trans_lt x
  apply (a _ (soundStep G Z b)).not_gt
  unfold score
  apply sum_lt_sum _ ⟨h,mem_Icc.mpr p,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => card_le_card (shrinks G Z _ _ _ _)
  apply sum_lt_sum _ ⟨k,mem_Icc.mpr q,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (shrinks G Z _ _ _ _)
  apply sum_lt_sum _ ⟨m,r,?_⟩
  · exact fun _ _ => sum_le_sum fun _ _ => card_le_card (shrinks G Z _ _ _ _)
  exact sum_lt_sum (fun _ _ => card_le_card (shrinks G Z _ _ _ _)) ⟨c,t,v⟩

def book (G : ∀ n, Family n) (n : ℕ) : ListAt := Classical.choose (minimize (G n))
theorem complete (G : ∀ n, Family n) (n : ℕ) : closed (G n) (book G n) :=
  tight (Classical.choose_spec (minimize (G n))).1 (Classical.choose_spec (minimize (G n))).2
theorem available (G : ∀ n, Family n) : StripGateAvoid.admissible (book G) := by
  intro n a h p k _ _
  have e := (Classical.choose_spec (minimize (G n))).1 h k
  exact (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans e)).trans
    (StripTriReserve.bound a (by have := p.1;omega))

#print axioms minimize
#print axioms tight
#print axioms complete
#print axioms available
end
end StripTriClosed
