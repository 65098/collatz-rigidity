-- Lean 4.30.0-rc2. No long alternating connection for distinct words.
import GuardLinkJumpSpan
open GuardLinkJumpGlobal
namespace GuardLinkJumpLimit
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure ForestJumpMixed
open IslandPortRatioFineJoint
noncomputable section
variable {n d N K : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j z : Arm n}
theorem limit (c : Complex f E W K) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (p : real (F f a))
    (X : x∈W) (Y : y∈W) (h : x≠y)
    (e : Linked f r E W a d N i j x y) (v : Linked f r E W a d N i z x y) :
    fee (F f a) i j z ≤ 2^(height n-K) := by
  have B := ForestJumpSize.bound c g A X Y h i.1 i.2
  have pos : 0<(fee (F f a) i j z:ℤ) := by unfold fee radix;positivity
  have u := ForestJumpSize.price pos B.1 (GuardLinkJumpSpan.divisible g k R A p X Y e v)
  exact_mod_cast u.trans B.2
#print axioms limit
end
end GuardLinkJumpLimit
