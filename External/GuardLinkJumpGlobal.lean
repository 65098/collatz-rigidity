-- Lean 4.30.0-rc2. No global small-width assumption. N dominates local box tops.
import GuardLinkJumpComponent
namespace GuardLinkJumpGlobal
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure ForestJumpMixed
open IslandPortRatioFineJoint
noncomputable section
variable {n d w O T N : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
inductive Linked (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ)
    (a d N : ℕ) : Arm n → Arm n → ℕ → ℕ → Prop where
  | localBox {i j : Arm n} {x y O T w : ℕ} : 3*w≤d → T+w≤N →
      Box (F f a) O T w i → Box (F f a) O T w j →
      Reach f r E W i j x y → Linked f r E W a d N i j x y
  | flip {i j : Arm n} {x y : ℕ} : Linked f r E W a d N i j x y → Linked f r E W a d N j i x y
  | rev {i j : Arm n} {x y : ℕ} : Linked f r E W a d N i j x y → Linked f r E W a d N i j y x
  | words {i j : Arm n} {x y z : ℕ} : Linked f r E W a d N i j x y → Linked f r E W a d N i j y z →
      Linked f r E W a d N i j x z
  | arms {i j l : Arm n} {x y : ℕ} : Linked f r E W a d N i j x y → Linked f r E W a d N j l x y →
      Linked f r E W a d N i l x y

theorem rescale {P : Pair n} (b : Box P O T w i) (q : T+w≤N) :
    weight P 0 0 N i = ((3:ℤ)^O*2^(N-(T+w))) * weight P O T w i := by
  unfold weight
  have h := b.1
  have g := b.2.2.2
  rw [zero_add, Nat.sub_zero,show N-timeN P i=N-(T+w)+(T+w-timeN P i) by omega,pow_add]
  calc
    _ = (3:ℤ)^(O+(oddN P i-O)) * (2^(N-(T+w))*2^(T+w-timeN P i)) := by
      rw [Nat.add_sub_of_le h]
    _ = _ := by rw [pow_add];ring

theorem globalRatio (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E)
    (e : Linked f r E W a d N i j x y) :
    weight (F f a) 0 0 N i * delta f r a j x y =
    weight (F f a) 0 0 N j * delta f r a i x y := by
  induction e with
  | localBox l q b c e =>
    rw [rescale b q,rescale c q,mul_assoc,mul_assoc,exactRatio g k R A l (.seed b c e)]
    simp only [mul_assoc]
  | flip _ h => exact h.symm
  | rev _ h => unfold delta at *;linarith only [h]
  | words _ _ h q => unfold delta at *;linarith only [h,q]
  | @arms i j m x y _ _ h q =>
    have pos : 0<weight (F f a) 0 0 N j := by unfold weight;positivity
    apply mul_left_cancel₀ pos.ne'
    linear_combination weight (F f a) 0 0 N i*q + weight (F f a) 0 0 N m*h
theorem times (e : Linked f r E W a d N i j x y) :
    timeN (F f a) i ≤ N ∧ timeN (F f a) j ≤ N := by
  induction e with
  | localBox _ q b c _ => exact ⟨b.2.2.2.trans q,c.2.2.2.trans q⟩
  | flip _ h => exact h.symm
  | rev _ h => exact h
  | words _ _ h _ => exact h
  | arms _ _ h q => exact ⟨h.1,q.2⟩
#print axioms globalRatio
end
end GuardLinkJumpGlobal
