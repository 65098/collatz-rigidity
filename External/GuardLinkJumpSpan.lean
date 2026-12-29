-- Lean 4.30.0-rc2. Arbitrary span across overlapping clock boxes.
import GuardLinkJumpGlobal
open GuardLinkJumpGlobal
namespace GuardLinkJumpSpan
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure ForestJumpMixed
open IslandPortRatioFineJoint
noncomputable section
variable {n d N K : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j z : Arm n}
theorem divisible (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (p : real (F f a))
    (X : x∈W) (Y : y∈W)
    (e : Linked f r E W a d N i j x y) (h : Linked f r E W a d N i z x y) :
    (fee (F f a) i j z:ℤ) ∣ delta f r a i x y := by
  have pos : 0<radix n := Nat.two_pow_pos _
  have dv (u : Arm n) : (radix n:ℤ) ∣ delta f r a u x y := by
    have H := congrArg Prod.snd ((info p ((g y Y).1 a A).1 u.1).2.trans
      (info p ((g x X).1 a A).1 u.1).2.symm)
    have q : Nat.ModEq (radix n) (value (F f a) u.1 u.2 (r y a)) (value (F f a) u.1 u.2 (r x a)) := by
      rcases u with ⟨v,b0⟩
      cases b0
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  let P := F f a
  have L := ForestJumpDiv.two pos (dv i) (dv j) (globalRatio g k R A e)
  have M := ForestJumpDiv.three pos (dv i) (dv z) (globalRatio g k R A h)
  have t0 : timeN P i≤N := (times e).1
  have t1 : timeN P j≤N := (times e).2
  simp only [zero_add,Nat.sub_zero] at L M
  rw [show (N-timeN P i)-(N-timeN P j)=timeN P j-timeN P i by omega] at L
  unfold fee
  push_cast
  exact ForestJumpDiv.combine pos L M

theorem span (c : Complex f E W K) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (p : real (F f a))
    (Y : y∈W) {U : Finset ℕ} (sub : U⊆W)
    (e : ∀ x∈U,Linked f r E W a d N i j x y ∧ Linked f r E W a d N i z x y) :
    U.card ≤ 2^(height n-K)/fee (F f a) i j z + 1 := by
  have pos : 0<fee (F f a) i j z := by unfold fee radix;positivity
  apply ForestJumpFiber.cap U (V f r a i) (V f r a i y) pos
  · exact fun x H => divisible g k R A p (sub H) Y (e x H).1 (e x H).2
  intro x X u H N
  have B := ForestJumpSize.bound c g A (sub X) (sub H) N i.1 i.2
  exact ⟨sub_ne_zero.mp B.1,by push_cast;exact B.2⟩
#print axioms span
end
end GuardLinkJumpSpan
