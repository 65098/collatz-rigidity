-- Lean 4.30.0-rc2. Adapt ForestWindowFloor to the union of protected history rows.
import IslandPortRatioLotDual
import StripPoolWindows
namespace IslandPortRatioLotSpread
open GuardDualTable ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolSample StripPoolPolicy StripPoolOnline StripPoolShieldHistory
open IslandPortRatioLotDual StripNearTest StripPreSpan IslandPortRatioLotShield
open FloorVisits Clock24 StripPoolQuadratic StripPoolWindows
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
theorem floorBound {w u s : ℕ} (a : 2^128≤n) (eq : w=count n*num n)
    (e : w^2 ≤ u*(w+8*GuardLinkTopWindow.K n*(s+2))) :
    2^(983*height n/1000-13)<u*(s+3) := by
  have big := (StripPoolRates.room a).1
  unfold count num at eq
  rw [←pow_add] at eq
  have cap : w≤GuardLinkTopWindow.K n := by
    rw [eq];unfold GuardLinkTopWindow.K g
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  have q : w^2≤2^(983*height n/1000-13)*(8*GuardLinkTopWindow.K n) := by
    apply e.trans
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [mul_assoc u (s+3)]
    apply Nat.mul_le_mul_left
    linarith only [cap,Nat.zero_le (GuardLinkTopWindow.K n)]
  unfold GuardLinkTopWindow.K g at q
  rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_add,eq,←pow_mul] at q
  exact q.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))
def Spread (S : Finset ℕ) (D : ℕ → Data n) :=
  ∀ (X Z T P J F : ℕ → ℕ) (U : Finset ℕ) (s : ℕ),
  (∀ i∈S,∃ j b,out (D i) j b=Z i) →
  (∀ i∈S,Landing (2^height n) (X i) (Z i) (T i)) →
  (∑ i∈S,odds (X i) (T i))≤2^s →
  (∀ i∈S,F i∈U) → (∀ v∈U,Aligned n (cell S F v) X T P J) →
  2^(983*height n/1000-13)<U.card*(s+3)
theorem spread (a : 2^128≤n) (h : Bundle f S D) : Spread S D := by
  intro X Z T P J F U s r L H d w
  apply floorBound a h.1
  apply (StripPoolWindows.total a (Z:=Z) _ _ L H d w).2
  · intro i I
    obtain ⟨j,b,e⟩ := r i I
    obtain ⟨_,_,_,m⟩ := (h.2.1 i I).2.2
    rw [←e];exact (m j b).2
  intro i I k A ne
  obtain ⟨j,b,e⟩ := r i I
  obtain ⟨l,c,t⟩ := r k A
  rw [←e,←t];exact h.2.2 i I k A ne j b l c
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ Spread S D := by
  apply (IslandPortRatioLotDual.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t⟩
  exact ⟨a,f,o,h,S,D,t,spread a t⟩
#print axioms floorBound
#print axioms forced
end
end IslandPortRatioLotSpread
