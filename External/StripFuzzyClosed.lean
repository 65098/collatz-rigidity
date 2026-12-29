-- Lean 4.30.0-rc2. Apply the pattern filter to ready tables with universal protection.
import StripFuzzyTrim
namespace StripFuzzyClosed
open StripTriGraph StripTriPeel StripTriCost StripTriRound StripRectFilter
open StripTriNetwork StripTriReserve StripGateCore ForestGateUniversal
open ForestLateTable ForestGateFamily GuardDualTable GateTest Finset Classical
open StripFuzzyBand (Clear)
open StripRectThrough
noncomputable section
variable {n : ℕ}
def G (n : ℕ) : Family n := fun S D => StripLooseClosed.Closed S D ∧ ∀ i∈S, Clear (D i)
def history (n : ℕ) := Classical.choose (best (G n) (StripRectScale.pattern n))
def avoid (n : ℕ) := forbid n (history n)
def Closed (S : Finset ℕ) (D : ℕ → Data n) := G n S D ∧ passes (avoid n) S D
theorem available :
    StripGateAvoid.admissible (avoid) := by
  intro n a h p k q _
  have t := (Classical.choose_spec (best (G n) (StripRectScale.pattern n))).1
  apply le_trans _ (StripTriReserve.bound (k:=k) a (by have := p.1;omega : 0<h))
  apply Nat.mul_le_mul_right
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro m u
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro c v
  obtain ⟨w,d⟩ := t h p k q m u c v
  obtain ⟨T,e,f,g⟩ := StripTriPeel.peel (lim n h (h-m)) (lim n h (m-k)) (history n h m k c)
  have empty : T=∅ := by
    by_contra z
    obtain ⟨U,l,⟨x,r⟩,s⟩ := StripRectScale.forceShape n a h p k q m u c v T (e.trans w) (nonempty_iff_ne_empty.mpr z) f
    exact disjoint_left.mp (d U ((l.trans e).trans subset_union_left) s) r (e (l r))
  rw [empty,sdiff_empty] at g
  exact g.trans (StripTriReserve.mono w)


def omitSet (h : ℕ) := StripLooseClosed.omitSet h ∪ StripGateAvoid.loss avoid h
theorem paid : Summable (StripGateClock.scaled omitSet) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled; positivity) _
    (StripLooseClosed.paid.add (StripGateAvoid.paid available))
  intro h
  unfold StripGateClock.scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)) (by positivity)
open StripLooseClosed (catchList)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Closed S D := by
  apply ((ForestLateSelect.forced _ paid bad).and_eventually
    (Filter.eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨T,D,t,y,v⟩,a⟩
  obtain ⟨S,b,g,h,d⟩ := StripFuzzyTrim.trim a t v
  have f (i) (u : i∈S) := y i (b u)
  have m (i) (u : i∈S) (j) : X (D i) j ∉ reject ((D i).h j) :=
    fun z => (f i u).2 j (mem_union_left _ (mem_union_left _ (mem_union_left _ z)))
  refine ⟨S,D,⟨⟨⟨⟨⟨⟨g,fun i u => ⟨(f i u).1,ForestLateTriple.link a g u
    (fun j z => m i u j (mem_union_left _ z))⟩,h⟩,
    fun i u j k l => clear (by omega) g u l (m i u j)⟩,?_⟩,fun i u => StripFuzzyCount.exactClear (d i u)⟩,?_⟩,d⟩,?_⟩ <;> intro i u j k l e <;> apply (f i u).2 j
  · apply mem_union_left
    apply mem_union_left
    apply mem_union_right
    exact catchList (by omega) (ok (source g u)) l e
  · apply mem_union_left
    apply mem_union_right
    exact catchList (by omega) (ok (source g u)) l e
  apply mem_union_right
  exact catchList (by omega) (ok (source g u)) l e
#print axioms available
#print axioms forced
end
end StripFuzzyClosed

