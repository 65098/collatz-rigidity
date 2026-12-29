-- Lean 4.30.0-rc2. One translation per arm for all rows at once.
import GuardLinkFlowThin
import IslandPortRatioFinePack
namespace GuardLinkFlowInside
open GuardLinkFlowSpace
open GuardLinkFlowAvoid
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open IslandPortRatioPalette IslandPortRatioLotMask StripPoolAfter StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n : ℕ}
def choices (n : ℕ) := 2^(99*height n/100)
theorem space (a : 2^128≤n) :
    choices n*radix n ≤ block n ∧ big n*((n+1)*2*StripPoolAfter.factor n*(2*tol n))<choices n := by
  have h := high a
  have r := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at r
  have b : (n+1)*2≤2^(n+2) := by rw [pow_succ];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  unfold choices big radix block StripPoolAfter.factor speed tol g
  constructor
  · rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)))
  rw [←pow_add,mul_comm 2 (2^_),←pow_succ,←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)
theorem pickShift (a : 2^128≤n) (U : ℕ → Finset ℕ) (s : ∀ t,(U t).card≤(n+1)*2)
    (Y : ℕ → ℕ → ℕ) (inj : ∀ t,Function.Injective (Y t)) :
    ∃ b<choices n,∀ t<big n,Y t b∉halo n (U t) := by
  let bad := fun t => (range (choices n)).filter fun b => Y t b∈halo n (U t)
  have k (t) (_ : t∈range (big n)) : (bad t).card≤(n+1)*2*StripPoolAfter.factor n*(2*tol n) := by
    apply le_trans _ ((countHalo n (U t)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (s t))))
    exact card_le_card_of_injOn (Y t) (fun i I => (mem_filter.mp I).2) (inj t).injOn
  have l := (card_biUnion_le (s:=range (big n)) (t:=bad)).trans (sum_le_card_nsmul _ _ _ k)
  rw [card_range,smul_eq_mul] at l
  obtain ⟨x,X,w⟩ := not_subset.mp (show ¬range (choices n) ⊆ (range (big n)).biUnion bad from
    fun e => (space a).2.not_ge (by simpa only [card_range] using (card_le_card e).trans l))
  exact ⟨x,mem_range.mp X,fun t T v => w (mem_biUnion.mpr ⟨t,mem_range.mpr T,mem_filter.mpr ⟨X,v⟩⟩)⟩
theorem inside (a : 2^128≤n) (S : Finset (Arm n)) (Y : Arm n → ℕ → ℕ → ℕ)
    (inj : ∀ j t,Function.Injective (Y j t))
    (sh : ∀ j∈S,∀ t<big n,∀ b<choices n,Y j t b∈shell n) :
    ∃ f : Arm n → ℕ, (∀ j∈S,f j<choices n) ∧ ∀ t<big n,∀ j∈S,∀ z∈S,j≠z →
      Strong n (Y j t (f j)) (Y z t (f z)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert j S u ih =>
    have sh0 := fun z (Z : z∈S) => sh z (mem_insert_of_mem Z)
    obtain ⟨f,F,G⟩ := ih sh0
    let U := fun t => S.image fun z => Y z t (f z)
    have size0 (t) : (U t).card≤(n+1)*2 :=
      card_image_le.trans (by simpa [Arm,IslandPortRatioRelay.Col] using card_le_univ S)
    obtain ⟨b,B,r⟩ := pickShift a U size0 (Y j) (inj j)
    have q (t) (T : t<big n) (z) (Z : z∈S) : Strong n (Y z t (f z)) (Y j t b) := by
      have := high a
      exact GuardLinkFlowAvoid.clear (U:=U t) (by omega) (mem_image_of_mem (fun k => Y k t (f k)) Z)
        (sh0 z Z t T _ (F z Z)) (sh j (mem_insert_self ..) t T b B) (r t T)
    let f' := Function.update f j b
    have x : f' j=b := by simp [f']
    have y (z) (Z : z∈S) : f' z=f z := Function.update_of_ne (by rintro rfl;contradiction) _ _
    refine ⟨f',?_,?_⟩
    · intro z Z
      rcases mem_insert.mp Z with rfl|v
      · rwa [x]
      rw [y z v];exact F z v
    intro t T z Z l L0 ne
    rcases mem_insert.mp Z with rfl|v <;> rcases mem_insert.mp L0 with rfl|w
    · exact (ne rfl).elim
    · rw [x,y _ w];exact StripPoolAfter.symm (q t T _ w)
    · rw [x,y _ v];exact q t T _ v
    rw [y _ v,y _ w];exact G t T _ v _ w ne
#print axioms inside
end
end GuardLinkFlowInside
