-- Lean 4.30.0-rc2. The rectangle pays for all vertices on both sides.
import GuardLinkQuietActive
namespace GuardLinkQuietBound
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
open GuardLinkQuietActive ForestJumpMixed IslandPortRatioFineJoint
noncomputable section
variable {n d N : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {a : ℕ} {i j z : Arm n}
theorem price (c : Complex f E W 0) (p : ∀ m∈E,real (F f m))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (g : ∀ z∈W, RowsAt f z E (r z))
    (R : Rules f r E W d) (L : a∈E) (u : A⊆W) (v : B⊆W) (H : Grid f r E A B)
    (h : Disjoint A B) {b : ℕ} (X : 2^b≤A.card) (Y : 2^b≤B.card)
    (e : Chain f r E A B a d N i j) (t : Chain f r E A B a d N i z) :
    2^b*fee (F f a) i j z≤2^height n := by
  have b0 : 0<2^b := Nat.two_pow_pos _
  obtain ⟨y,m⟩ := card_pos.mp (b0.trans_le Y)
  have link := fun x (w : x∈A ∪ B) =>
    And.intro (entire p g u v H (card_pos.mp (b0.trans_le X)) m e w)
      (entire p g u v H (card_pos.mp (b0.trans_le X)) m t w)
  have D := GuardLinkJumpSpan.span c g k R L (p a L) (v m) (union_subset u v) link
  rw [card_union_of_disjoint h,Nat.sub_zero] at D
  exact (Nat.le_div_iff_mul_le (show 0<fee (F f a) i j z by unfold fee radix;positivity)).mp (by omega)
theorem exponent {P : Pair n} {b : ℕ} (h : 2^b*fee P i j z≤2^height n) :
    2*(b+2+(timeN P j-timeN P i))+3*(oddN P i-oddN P z)≤2*height n := by
  let t := timeN P j-timeN P i
  let o := oddN P i-oddN P z
  have r : 2^2≤radix n := Nat.pow_le_pow_right (by decide) (by omega)
  have l : 2^(b+2+t)*3^o≤2^height n := by
    rw [pow_add,pow_add,mul_assoc,mul_assoc]
    unfold fee at h
    rw [mul_assoc (radix n)] at h
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ r)) h
  have w : 2^(2*(b+2+t)+3*o)≤(2:ℕ)^(2*height n) := by
    rw [pow_add,mul_comm 2 (b+2+t),pow_mul,pow_mul,mul_comm 2 (height n),pow_mul]
    have f : (2^3)^o ≤ (3^o)^2 := by
      rw [←pow_mul 3 o 2,mul_comm o 2,pow_mul 3 2 o]
      exact Nat.pow_le_pow_left (by decide) _
    exact (Nat.mul_le_mul_left _ f).trans (by rw [←mul_pow];exact Nat.pow_le_pow_left l _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w
#print axioms price
#print axioms exponent
end
end GuardLinkQuietBound
