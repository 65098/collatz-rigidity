-- Lean 4.30.0-rc2. Alternate freely between paths in words and paths in arm labels.
import GuardLinkJumpNetwork
namespace GuardLinkJumpClosure
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
inductive Closed (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ)
    (a O T w : ℕ) : Arm n → Arm n → ℕ → ℕ → Prop where
  | seed {i j : Arm n} {x y : ℕ} : Box (F f a) O T w i → Box (F f a) O T w j →
      Reach f r E W i j x y → Closed f r E W a O T w i j x y
  | flip {i j : Arm n} {x y : ℕ} : Closed f r E W a O T w i j x y → Closed f r E W a O T w j i x y
  | rev {i j : Arm n} {x y : ℕ} : Closed f r E W a O T w i j x y → Closed f r E W a O T w i j y x
  | words {i j : Arm n} {x y z : ℕ} : Closed f r E W a O T w i j x y → Closed f r E W a O T w i j y z →
      Closed f r E W a O T w i j x z
  | arms {i j l : Arm n} {x y : ℕ} : Closed f r E W a O T w i j x y → Closed f r E W a O T w j l x y →
      Closed f r E W a O T w i l x y

def delta (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a : ℕ) (i : Arm n) (x y : ℕ) :=
  V f r a i x - V f r a i y
theorem exactRatio (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (l : 3*w≤d)
    (e : Closed f r E W a O T w i j x y) :
    weight (F f a) O T w i * delta f r a j x y =
    weight (F f a) O T w j * delta f r a i x y := by
  induction e with
  | seed b c e =>
    have h := path g k R A l b c e
    unfold potential at h
    unfold delta
    linarith only [h]
  | flip _ h => exact h.symm
  | rev _ h => unfold delta at *;linarith only [h]
  | words _ _ h q => unfold delta at *;linarith only [h,q]
  | @arms i j m x y _ _ h q =>
    have pos : 0<weight (F f a) O T w j := by unfold weight;positivity
    apply mul_left_cancel₀ pos.ne'
    linear_combination weight (F f a) O T w i*q + weight (F f a) O T w m*h
#print axioms exactRatio
end
end GuardLinkJumpClosure
