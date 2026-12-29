-- Lean 4.30.0-rc2. Apply the pattern filter to ready tables with universal protection.
import StripRectRows
import StripLoosePrice
namespace StripLooseClosed
open StripTriGraph StripTriPeel StripTriCost StripTriRound StripRectFilter
open StripTriNetwork StripTriReserve StripGateCore ForestGateUniversal
open ForestLateTable ForestGateFamily GuardDualTable GateTest Finset Classical
open StripLooseConflict StripRectThrough
noncomputable section
variable {n : ℕ}
def G (n : ℕ) : Family n := fun S D => ready S D ∧ ∀ i∈S, Clear (D i)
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


def omitSet (h : ℕ) := StripRectPrice.erase StripRectScale.pattern h ∪ StripGateAvoid.loss avoid h
theorem paid : Summable (StripGateClock.scaled omitSet) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled; positivity) _
    ((StripRectPrice.paid _ StripRectScale.forceShape).add (StripGateAvoid.paid available))
  intro h
  unfold StripGateClock.scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)) (by positivity)
theorem catchList {Z : StripGateAvoid.Book} {F : Data n} {j k}
    (a : 5000≤n) (d : Ok F) (l : F.h k<F.h j)
    (e : (F.z j,F.v k)∈Z n (F.h j) (F.h k)) :
    X F j∈StripGateAvoid.loss Z (F.h j) := by
  obtain ⟨p,s,t,_⟩ := d.2 j
  obtain ⟨q,r,_,z,_⟩ := d.2 k
  have y : prefixAt (X F j) (F.h k)=X F k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  have w : ∃ r, 5000 ≤ r ∧ InBlock (F.h j) r := ⟨n,by omega,p⟩
  rw [StripGateAvoid.loss,dif_pos w,ForestGateUniversal.unique w.choose_spec.2 p]
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    mem_filter.mpr ⟨s,_,_,e,s,by rw [y];exact r,_,_,t,by rw [y];exact z⟩⟩


theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Closed S D := by
  apply ((ForestLateSelect.forced _ paid bad).and_eventually
    (Filter.eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨T,D,t,y,v⟩,a⟩
  obtain ⟨S,b,g,h,d⟩ := StripLoosePrice.trim a t v
  have f (i) (u : i∈S) := y i (b u)
  have m (i) (u : i∈S) (j) : X (D i) j ∉ reject ((D i).h j) :=
    fun z => (f i u).2 j (mem_union_left _ (mem_union_left _ z))
  refine ⟨S,D,⟨⟨⟨⟨g,fun i u => ⟨(f i u).1,ForestLateTriple.link a g u
    (fun j z => m i u j (mem_union_left _ z))⟩,h⟩,
    fun i u j k l => clear (by omega) g u l (m i u j)⟩,?_⟩,d⟩,?_⟩ <;> intro i u j k l e <;> apply (f i u).2 j
  · apply mem_union_left
    apply mem_union_right
    exact catchList (by omega) (ok (source g u)) l e
  apply mem_union_right
  exact catchList (by omega) (ok (source g u)) l e
#print axioms available
#print axioms forced
end
end StripLooseClosed
