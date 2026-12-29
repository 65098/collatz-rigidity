-- Lean 4.30.0-rc2. Adapted from ForestCoreFilter and ForestDualWide:
-- combine the two summable exceptional sets before choosing the gate witnesses.
import StripGateBuckets
import ForestCoreMatrix
namespace StripBucketClean
open ForestDualFilter StripGateClock StripGateAvoid StripGateCore Finset Classical
noncomputable section
def banned (j : ℕ) := loss deleted j ∪ loss StripGateBuckets.drop j
def clean (S : ℕ → Finset ℕ) (j : ℕ) := joint S j \ banned j
theorem retain {S : ℕ → Finset ℕ} (s : ∀ j, S j ⊆ Good j)
    (v : ¬Summable (scaled S)) : ¬Summable (scaled (clean S)) := by
  intro a
  apply ForestCoreFilter.retain s v
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _
    (a.add (StripGateAvoid.paid StripGateBuckets.small))
  intro j
  have sub : ForestCoreFilter.clean S j ⊆ clean S j ∪ loss StripGateBuckets.drop j := by
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    by_cases e : x∈loss StripGateBuckets.drop j
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨u,fun h =>
      (mem_union.mp h).elim t e⟩)
  unfold scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card sub).trans (card_union_le _ _))) (by positivity)) (by positivity)
end
#print axioms retain
end StripBucketClean

namespace StripBucketWide
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists IslandPortGateDest
open GateTest FloorVisits CrossScale Clock24 Finset Classical Filter ForestDualGate StripGatePixel
def Free (n : ℕ) (Z F : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ), n<I.card ∧ ∀ j∈I, InBlock j n ∧
    prefixAt y j ∈ IslandPortDigitGate.pool j ∧ prefixAt y j ∉ StripGateRepeat.bad j ∧ prefixAt y j ∈ StripGateDual.both j ∧
    prefixAt y j ∉ StripBucketClean.banned j ∧
    ∀ m z, Landing (2^height n) (prefixAt y j) z m →
      (ready n z ∧ dest n z∉Z) ∧ phase j (bits n) z m (Clock24.odds (prefixAt y j) m) ∉ F

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free n Z F := by
  by_contra fail
  obtain ⟨N,h⟩ := eventually_atTop.mp ((not_frequently.mp fail).and (eventually_ge_atTop (2^128)))
  have ex (n : ℕ) : ∃ Z F : Finset ℕ, N≤n →
      Z.card ≤ cap n ∧ F.card≤cap n ∧ ¬Free n Z F := by
    by_cases l : N≤n
    · have a := (h n l).1
      push Not at a
      obtain ⟨Z,F,c,d,m⟩ := a
      exact ⟨Z,F,fun _ => ⟨c,d,m⟩⟩
    exact ⟨∅,∅,fun t => (l t).elim⟩
  choose Z F hz using ex
  let A := fun j n => N≤n ∧ InBlock j n
  let D : Book := fun j b => if t : ∃ n, A j n then
    if b=height t.choose then irregular t.choose else if b=lower t.choose then Z t.choose else ∅
    else ∅
  have small : ForestGateTrim.Small D := by
    apply Eventually.of_forall
    intro j b _ _
    unfold D
    split
    next t =>
      obtain ⟨l,u⟩ := t.choose_spec
      split
      next e => rw [e]; exact firstCost (h _ l).2 u
      split
      next e =>
        rw [e]
        exact (Nat.mul_le_mul_left _ (hz _ l).1).trans (ForestDualGate.secondCost u)
      simp
    simp
  have ns := survives small (h N le_rfl).2 (F:=F) (fun n l => (hz n l).2.1) bad
  have ns' := StripBucketClean.retain (S:=U D N F)
    (fun j _ m => (mem_sdiff.mp (ForestGateKept.sub D j (mem_sdiff.mp m).1)).1) ns
  have s : ∀ j, StripBucketClean.clean (U D N F) j ⊆ IslandPortLowShare.edge j :=
    fun j _ m => StripGateDual.edgeOf (mem_filter.mp (mem_inter.mp (mem_sdiff.mp m).1).2).1
  obtain ⟨n,⟨y,T,c,p⟩,l⟩ :=
    ((ForestGateHistory.often s ns').and_eventually (eventually_ge_atTop N)).exists
  apply (hz n l).2.2
  refine ⟨y,T,c,?_⟩
  intro j a
  obtain ⟨b,e,ox⟩ := p j a
  obtain ⟨o,dual⟩ := mem_inter.mp (mem_sdiff.mp ox).1
  obtain ⟨m,d⟩ := mem_sdiff.mp o
  have g : InBlock j n := ⟨b,e⟩
  have pool := ForestGateKept.sub D j m
  refine ⟨g,pool,fun z => d (mem_union_left _ z),dual,(mem_sdiff.mp ox).2,fun i z q =>
    ⟨?_,ForestDualGate.avoid o ⟨l,g⟩ q⟩⟩
  have t : ∃ k, A j k := ⟨n,l,g⟩
  obtain ⟨lo,k,hi,_⟩ := scale (h n l).2 g
  have conv := (mem_filter.mp (edgeSub _ _ m)).2.2.1
  have norm : normal n z := by
    have no := ForestGateKept.avoid m (lo.trans k.le) hi q
    unfold D at no
    rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 g,if_pos rfl] at no
    exact fun u => no (mem_filter.mpr ⟨mem_range.mpr (q.2.1.trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))),u⟩)
  have large := (h n l).2
  obtain ⟨i',v,r,w,_⟩ := ForestGatePaths.single (show 20≤n by omega) b e pool
  have ip : 0 < i := (ForestGatePaths.time r q) ▸ w
  have readyZ : ready n z := ⟨norm,highSide q ip,by rw [← q.1];exact (WordCover.reach _ _).mp conv⟩
  obtain ⟨i0,b0⟩ := land (n:=n) conv
  have x := ForestGateKept.avoid m lo (k.le.trans hi) b0
  unfold D at x
  rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 g,if_neg k.ne,if_pos rfl] at x
  have eq := carry (by omega : 20≤n) q readyZ (Nat.zero_le _)
  change dest n (y%2^(j+1))=dest n z at eq
  rw [eq] at x
  exact ⟨readyZ,x⟩


#print axioms forced
end StripBucketWide
