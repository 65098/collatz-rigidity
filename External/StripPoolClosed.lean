-- Lean 4.30.0-rc2. All replacement rows protected. The forbidden pool can be chosen after the scale.
import StripPoolEdge
import StripRichAverage
namespace StripPoolClosed
open StripTriGraph StripTriPeel StripTriCost StripTriRound StripRectFilter
open StripTriNetwork StripTriReserve StripGateCore ForestGateUniversal
open ForestLateTable ForestGateFamily GuardDualTable GateTest Finset Classical
open StripFuzzyBand (Clear)
open StripFuzzyRows (Rich)
open StripRectThrough
noncomputable section
variable {n : ℕ}
def G (n : ℕ) (U : Finset ℕ) : Family n := fun S D =>
  StripRichClosed.Closed S D ∧ ∀ i∈S, StripPoolEdge.Clean U (D i)
def history (n : ℕ) (U : Finset ℕ) := Classical.choose (best (G n U) (StripRectScale.pattern n))
def avoid (n : ℕ) (U : Finset ℕ) := forbid n (history n U)
def Closed (U : Finset ℕ) (S : Finset ℕ) (D : ℕ → Data n) := G n U S D ∧ passes (avoid n U) S D
variable (W : ℕ → Finset ℕ)
theorem available :
    StripGateAvoid.admissible (fun n => avoid n (W n)) := by
  intro n a h p k q _
  have t := (Classical.choose_spec (best (G n (W n)) (StripRectScale.pattern n))).1
  apply le_trans _ (StripTriReserve.bound (k:=k) a (by have := p.1;omega : 0<h))
  apply Nat.mul_le_mul_right
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro m u
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro c v
  obtain ⟨w,d⟩ := t h p k q m u c v
  obtain ⟨T,e,f,g⟩ := StripTriPeel.peel (lim n h (h-m)) (lim n h (m-k)) (history n (W n) h m k c)
  have empty : T=∅ := by
    by_contra z
    obtain ⟨U,l,⟨x,r⟩,s⟩ := StripRectScale.forceShape n a h p k q m u c v T (e.trans w) (nonempty_iff_ne_empty.mpr z) f
    exact disjoint_left.mp (d U ((l.trans e).trans subset_union_left) s) r (e (l r))
  rw [empty,sdiff_empty] at g
  exact g.trans (StripTriReserve.mono w)


theorem addPaid {A B : ℕ → Finset ℕ}
    (p : Summable (StripGateClock.scaled A)) (q : Summable (StripGateClock.scaled B)) :
    Summable (StripGateClock.scaled (fun h => A h ∪ B h)) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled; positivity) _ (p.add q)
  intro h
  unfold StripGateClock.scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)) (by positivity)
def omitSet (h : ℕ) := (StripRichClosed.omitSet h ∪
  (StripPreSeries.reject h ∪ StripPoolSeries.hits W h)) ∪ StripGateAvoid.loss (fun n => avoid n (W n)) h
theorem paid : Summable (StripGateClock.scaled (omitSet W)) :=
  addPaid (addPaid StripRichClosed.paid (addPaid StripPreSeries.scaledPaid (StripPoolSeries.scaledPaid W)))
    (StripGateAvoid.paid (available W))

open StripLooseClosed (catchList)
theorem schedule (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Closed (W n) S D := by
  apply ((ForestLateSelect.forced _ (paid W) bad).and_eventually
    (Filter.eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨T,D,t,y,v⟩,a⟩
  obtain ⟨S,b,g,h,d,z⟩ := StripRichClosed.trim a t v
  have f (i) (u : i∈S) : GuardDualLift.Long (D i) ∧ ∀ j,X (D i) j∉StripRichClosed.omitSet ((D i).h j) :=
    ⟨(y i (b u)).1,fun j t => (y i (b u)).2 j (mem_union_left _ (mem_union_left _ t))⟩
  have prev : StripRichClosed.Closed S D := by
    have m (i) (u : i∈S) (j) : X (D i) j ∉ reject ((D i).h j) :=
      fun z => (f i u).2 j (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ z))))
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨g,fun i u => ⟨(f i u).1,ForestLateTriple.link a g u
      (fun j z => m i u j (mem_union_left _ z))⟩,h⟩,
      fun i u j k l => clear (by omega) g u l (m i u j)⟩,?_⟩,fun i u => StripFuzzyCount.exactClear (d i u)⟩,?_⟩,d⟩,?_⟩,z⟩,?_⟩ <;> intro i u j k l e <;> apply (f i u).2 j
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      exact catchList (by omega) (ok (source g u)) l e
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      exact catchList (by omega) (ok (source g u)) l e
    · apply mem_union_left
      apply mem_union_right
      exact catchList (by omega) (ok (source g u)) l e
    apply mem_union_right
    exact catchList (by omega) (ok (source g u)) l e
  refine ⟨S,D,⟨prev,?_⟩,?_⟩
  · intro i u j r l
    have q := (ok (source g u)).2 j
    exact StripPoolEdge.allowed W ⟨a,q.1⟩ (StripGateDual.edgeOf (mem_filter.mp q.2.1).1)
      (fun w => (y i (b u)).2 j (mem_union_left _ (mem_union_right _ (mem_union_right _ w))))
      (fun w => (y i (b u)).2 j (mem_union_left _ (mem_union_right _ (mem_union_left _ w)))) l
  intro i u j k l e
  exact (y i (b u)).2 j (mem_union_right _ (catchList (by omega) (ok (source g u)) l e))

def Works (n : ℕ) (U : Finset ℕ) := ∃ (S : Finset ℕ) (D : ℕ → Data n), Closed U S D
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∀ U, Works n U := by
  have pick (n : ℕ) : ∃ U, Works n U → ∀ V, Works n V := by
    by_cases p : ∀ V, Works n V
    · exact ⟨∅,fun _ => p⟩
    push Not at p
    obtain ⟨U,b⟩ := p
    exact ⟨U,fun e => (b e).elim⟩
  choose Q p using pick
  exact (schedule Q bad).mono p
#print axioms available
#print axioms schedule
#print axioms forced
end
end StripPoolClosed
