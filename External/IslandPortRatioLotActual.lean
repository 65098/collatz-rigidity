-- Lean 4.30.0-rc2. Adapt ForestWindowFloor to the union of protected history rows.
import IslandPortRatioLotShort
namespace IslandPortRatioLotActual
open GuardDualTable ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolSample StripPoolPolicy StripPoolOnline StripPoolShieldHistory
open IslandPortRatioLotDual StripNearTest StripPreSpan IslandPortRatioLotShield
open FloorVisits Clock24 StripPoolQuadratic StripPoolWindows
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
open IslandPortRatioLotShort GuardLinkTopWindow
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
def src (D : ℕ → Data n) (j : ℕ → Fin (n+1)) (b : ℕ → Bool) (i : ℕ) :=
  if b i then X (D i) (j i)+1 else X (D i) (j i)
def clock (D : ℕ → Data n) (j : ℕ → Fin (n+1)) (b : ℕ → Bool) (i : ℕ) :=
  if b i then (D i).t (j i) else (D i).m (j i)
theorem actual (a : 2^128≤n) (h : Bundle f S D)
    (j : ℕ → Fin (n+1)) (b : ℕ → Bool) (P J F : ℕ → ℕ) (U : Finset ℕ)
    (d : ∀ i∈S,F i∈U)
    (w : ∀ v∈U,Aligned n (cell S F v) (src D j b) (clock D j b) P J) :
    count n*num n≤U.card := by
  let Z := fun i => out (D i) (j i) (b i)
  apply short a h _ Z _ P J F U (fun i _ => ⟨j i,b i,rfl⟩) _ _ d w
  · intro i I
    obtain ⟨_,_,l,r,_⟩ := ((h.2.1 i I).2.1).2 (j i)
    unfold src Z clock out
    split
    · exact r
    exact l
  intro i I
  obtain ⟨⟨_,u⟩,_,_,_,l,r,_⟩ := ((h.2.1 i I).2.1).2 (j i)
  have e := ForestGateFiber.oddCount (src D j b i) (clock D j b i)
  have t := (scales a).2.2.1
  unfold M at t
  unfold clock at *
  cases c : b i <;> simp only [c, Bool.false_eq_true, ↓reduceIte] at e ⊢ <;> omega
#print axioms actual
end
end IslandPortRatioLotActual
