import ForestLotMerge
import ForestLotDigits
namespace LeftLot
open ForestLotShare IslandPortRatioLotDual IslandPortRatioLotShield StripPoolShieldHistory
open StripPoolPolicy StripPoolOnline StripPoolSample GuardDualTable GuardDualSlope
open ForestGateFamily Finset Filter GateTest Clock24 CrossScale GuardLinkOrbitTail
open GuardLinkFlowReal ForestTernaryCut ForestLotDigits

theorem separate {n k : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
    (a : Bundle f S D) (d : Digits S D k) (X Z T : ℕ → ℕ)
    (z : ∀ i∈S,target D i (Z i)) (s : ∀ i∈S,Tail n k (X i) (Z i) (T i)) :
    Set.InjOn (fun i => X i/2^(T i-bits n)) (S : Set ℕ) := by
  exact card_image_iff.mp ((d.2 X Z T z s).2.trans a.1.symm)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ IslandPortRatioLotSpread.Spread S D ∧ Diffuse S D ∧
        ForestLotMerge.Merge S D ∧
        ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits S D k := by
  apply (ForestLotDigits.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,g,w,d⟩
  exact ⟨a,f,o,h,S,D,t,g,w,ForestLotMerge.merge a t,d⟩

#print axioms separate
#print axioms forced
end LeftLot
