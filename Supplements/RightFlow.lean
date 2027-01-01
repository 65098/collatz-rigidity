import StripPoolWeighted
namespace RightFlow
open StripPoolFlow StripPoolShieldJoint StripPoolSample StripPoolWeighted Finset
open GuardDualSlope IslandPortRatioPoolWord ForestGateFamily
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolQuadratic StripPoolWindows StripPoolShieldJoint
open ForestPoolPairs ForestHiddenPrefix StripPoolBlind GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioAbsoluteHit IslandPortRatioAbsoluteApart
open StripPoolFlow
variable {n : ℕ} {W E V U : Finset ℕ} {f : ℕ → Sample n} {r0 : ℕ → ℕ → ℕ}
variable {w : ℕ → ℕ → ℝ} {M0 : ℝ} {C : ℕ → Finset ℕ} {D : ℕ → ℕ}
theorem energy (ha : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (h : ∀ i∈V,∀ j∈U,0≤w i j)
    (cap : ∀ i∈V,row U w i ≤ M0)
    (sz : ∀ j∈U,fine n (C j))
    (r : ∀ i∈V,∀ j∈U,0<w i j → arc f r0 E (C j) (D j) i) :
    ∑ j∈U,(loadV V w j)^2 ≤ (2:ℝ)^(996*height n/1000)*M0^2 := by
  let S := V.filter fun i => 0<row U w i
  have s : S⊆V := filter_subset ..
  have eq (j) (hj : j∈U) : loadV S w j = loadV V w j := by
    apply sum_subset s
    intro i hi hn
    have u : w i j ≤ row U w i := single_le_sum (h i hi) hj
    exact le_antisymm (u.trans (le_of_not_gt fun d => hn (mem_filter.mpr ⟨hi,d⟩))) (h i hi j hj)
  refine le_trans (le_of_eq (sum_congr rfl fun j hj => congrArg (fun x : ℝ => x^2) (eq j hj).symm)) ?_
  exact StripPoolWeighted.bound ha p c g (s.trans b) (fun i hi => h i (s hi))
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => cap i (s hi)) sz (fun i hi => r i (s hi))
#print axioms energy
end RightFlow
