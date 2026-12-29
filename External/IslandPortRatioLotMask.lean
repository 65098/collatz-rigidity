-- Lean 4.30.0-rc2. Delete every row with a single non-Strong endpoint against an arbitrary list.
import IslandPortRatioLotPaid
import ForestWordPair
namespace IslandPortRatioLotMask
open IslandPortRatioLot IslandPortRatioOrdered IslandPortRatioLotKeys StripPoolBeyond
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs StripPreSpan StripFuzzySpan
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ}
def halo (n : ℕ) (Z : Finset ℕ) :=
  (extra n Z).biUnion fun x => Icc (x-(tol n-1)) (x+(tol n-1))
theorem countHalo (n : ℕ) (Z : Finset ℕ) :
    (halo n Z).card≤Z.card*factor n*(2*tol n) := by
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ (StripPoolAfter.size _ _))
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  rw [Nat.card_Icc]
  have r : 0<tol n := Nat.two_pow_pos _
  omega

def hit (P : Pair n) (Z : Finset ℕ) :=
  (univ : Finset (Fin (n+1) × Bool)).biUnion fun c =>
    ((rows P).filter fun x => out (atRow P x) c.1 c.2∈halo n Z).image fun x => word (atRow P x)
theorem countHit {P : Pair n} (p : real P) (Z : Finset ℕ) :
    (hit P Z).card≤(n+1)*2*(Z.card*factor n*(2*tol n)) := by
  apply card_biUnion_le.trans
  rw [show (n+1)*2= (univ : Finset (Fin (n+1) × Bool)).card by simp,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨j,b⟩ _
  apply card_image_le.trans
  apply le_trans _ (countHalo n Z)
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have m := ForestCoreSync.matching g.1.1.1.1.1.1.1.1 j j
  apply card_le_card_of_injOn (fun x => out (atRow P x) j b) (fun x t => (mem_filter.mp t).2)
  intro x t y u e
  have r := (mem_erase.mp (mem_filter.mp t).1).2
  have s := (mem_erase.mp (mem_filter.mp u).1).2
  cases b
  · exact m.1 r s e
  exact m.2 r s e

theorem clear {P : Pair n} {Z : Finset ℕ} {x : ℕ} (a : 2^128≤n) (p : real P)
    (u : x∈rows P) (b : word (atRow P x)∉hit P Z) (j : Fin (n+1)) (c : Bool)
    {z} (e : z∈Z) (s : z∈shell n) : Strong n z (out (atRow P x) j c) := by
  have h := p.1.2.2.2.2.2.2.2.1 P.v p.2.2
  have d := (ForestPoolAvoid.far a h p.2.1 (mem_erase.mp u).2 j c).1
  apply lift (StripPreSpan.size a (p.1.1.2 0).1).1 Z e s d
  intro y t _ q
  apply b
  refine mem_biUnion.mpr ⟨(j,c),mem_univ _,mem_image.mpr ⟨x,mem_filter.mpr ⟨u,?_⟩,rfl⟩⟩
  apply mem_biUnion.mpr
  refine ⟨y,t,mem_Icc.mpr ?_⟩
  change y-(tol n-1)≤out (atRow P x) j c ∧ out (atRow P x) j c≤y+(tol n-1)
  exact ⟨Nat.sub_le_iff_le_add.mpr q.1,q.2⟩
#print axioms clear
#print axioms countHit
end
end IslandPortRatioLotMask
