-- Lean 4.30.0-rc2. Fix m shared tables and their hidden words, then choose an arbitrary list and resolution.
import IslandPortRatioHiddenBox
namespace IslandPortRatioHiddenNear
open IslandPortRatioPoolWord IslandPortRatioHiddenList IslandPortRatioHiddenBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix ForestHiddenBlock StripPoolBlind StripPoolSample
open StripPoolPolicy StripPoolAfter StripNearTest IslandPortRatioOrdered
open Finset Classical GuardDualSlope Filter GateTest
noncomputable section
variable {n : ℕ}
def near (n : ℕ) (pol : Policy n) :=
  ∃ f : ℕ → Sample n, Ordered (StripPoolPolicy.count n) (Done pol) f ∧
  ∀ m, 0<m → m≤20 → ∃ E⊆range (StripPoolPolicy.count n), E.card=m ∧
    (∀ i∈E,real (F f i)) ∧ ∃ Y : Finset ℕ, 2^exponent n m<Y.card ∧
    (∀ y∈Y, Hidden f y E) ∧
    ∀ Z : Finset ℕ,Z.card≤2^allowance n m →
    ∃ T⊆Y, 2^(exponent n m-1)<T.card ∧
      ∃ r : ℕ → ℕ → ℕ, (∀ y∈T, RowsAt f y E (r y) ∧
        ∀ i∈E,∀ j b,∀ z, (z∈Z ∧ z∈shell n ∨ ∃ x∈E,∃ h, h ≤ x ∧ z∈lot (f h)) →
          Strong n z (out (atRow (F f i) (r y i)) j b)) ∧
      ∀ k≤height n, ∃ U⊆T,T.card≤2^k*U.card ∧
        ∀ x∈U,∀ y∈U,∀ i∈E,∀ j b,
          out (atRow (F f i) (r x i)) j b≤out (atRow (F f i) (r y i)) j b+2^(height n-k)

theorem build (a : 2^128≤n) {pol : Policy n} (p : Blocks pol) : near n pol := by
  obtain ⟨f,o,g⟩ := p
  refine ⟨f,o,?_⟩
  intro m d l
  obtain ⟨E,s,e,r0,_,Y,v,h⟩ := g m l
  have ne := card_pos.mp (show 0<E.card by omega)
  refine ⟨E,s,e,r0,Y,v,h,?_⟩
  intro Z u
  obtain ⟨T,t,b,c⟩ := survive a l o s ne h v u
  choose! r w using c
  refine ⟨T,t,b,r,?_,?_⟩
  · intro y j
    refine ⟨(w y j).1,?_⟩
    intro i i0 k k0 z z0
    rcases z0 with h0|⟨x,q,m0,l0,e0⟩
    · exact (w y j).2 i i0 k k0 z (.inl h0)
    rw [(w y j).1.2 i i0 x q k k0]
    exact (w y j).2 x q k k0 z (.inr ⟨m0,l0,e0⟩)
  intro k k0
  obtain ⟨U,g0,p0,h0⟩ := group k0 ((Nat.two_pow_pos _).trans b)
  refine ⟨U,g0,p0,?_⟩
  intro x q y z i i0 j b0
  have X := (w x (g0 q)).1.1 i i0
  have Y0 := (w y (g0 z)).1.1 i i0
  exact side a (r0 i i0) X.1 Y0.1 (k:=k) (by rw [X.2.1,Y0.2.1];exact h0 x q y z) j b0
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Can (n:=n) (fun _ _ => True) ∧ ∀ pol : Policy n, Can pol → near n pol := by
  apply ((ForestHiddenBlock.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨c,q⟩,a⟩
  exact ⟨c,fun pol p => build a (q pol p)⟩
#print axioms forced
end
end IslandPortRatioHiddenNear
