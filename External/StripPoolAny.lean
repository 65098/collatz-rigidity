-- Lean 4.30.0-rc2. The two threshold crossings may have unrelated historical witnesses.
import StripPoolHistory
namespace StripPoolAny
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
noncomputable section
variable {n a y O T w H : ℕ} {f : ℕ → Sample n} {U W : Finset ℕ} {r : ℕ → MapRow}
open StripPoolDegree StripPoolWalk StripPreSpan StripPoolToll StripPoolLex StripPoolHeight
open GuardLinkJumpSafe StripTriStamp
variable {P : Pair n} {x : ℕ} {i j z : Arm n}
theorem locked (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (hi : Room P i (3*w)) (hj : Room P j (3*w))
    (b : Box P O T w i) (c : Box P O T w j) (A : hot P x y i) (B : hot P x y j) :
    Match P x y i j := by
  obtain ⟨u,t,q,g,h⟩ := B
  have f := universal a0 p s v hi hj b c A q
  have l := universal a0 p s v hi hj b c A g
  have e : score P O T w i j x=score P O T w i j y := by
    by_contra ne
    have iff0 : signAt (cell P x y j) u ↔ signAt (cell P x y j) t := by
      rw [f,l]
      simp [ne]
    unfold signAt at iff0
    rcases h with h|h
    · exact h.2.not_gt (iff0.mpr h.1)
    exact h.2.not_gt (iff0.mp h.1)
  apply localMatch b c
  simp only [score,StripPoolWalk.Y,slot,mul_sub] at e ⊢
  linarith only [e]

inductive Chain (P : Pair n) (x y : ℕ) (i : Arm n) : Arm n → Prop
  | start : hot P x y i → Chain P x y i i
  | step {j k O T w} : Chain P x y i j → Room P j (3*w) → Room P k (3*w) →
      Box P O T w j → Box P O T w k → hot P x y k → Chain P x y i k
theorem eqn (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (l : Chain P x y i j) : hot P x y j ∧ Match P x y i j := by
  induction l with
  | start h => exact ⟨h,rfl⟩
  | step _ hi hj b c H ih => exact ⟨H,extend ih.2 (locked a0 p s v hi hj b c ih.1 H)⟩

theorem multiple (a0 : 2^128≤n) (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (u : x∈W) (v : y∈W)
    (b : Chain (F f a) (r x).first (r y).first i j) (c : Chain (F f a) (r x).first (r y).first i z) :
    (fee (F f a) i j z:ℤ) ∣ (coord f a r i x:ℤ)-coord f a r i y := by
  have r0 {P : Pair n} {x y : ℕ} (p : real P) (s : x∈rows P) (t : y∈rows P) (z : Arm n) :
      (radix n:ℤ) ∣ Y P x y z := by
    have H := congrArg Prod.snd ((info p t z.1).2.trans (info p s z.1).2.symm)
    have q : Nat.ModEq (radix n) (value P z.1 z.2 y) (value P z.1 z.2 x) := by
      rcases z with ⟨v,b0⟩
      cases b0
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  have q := r0 p (e x u).2.2.1.1 (e y v).2.2.1.1
  have R : 0<radix n := Nat.two_pow_pos _
  have L := ForestJumpDiv.two R (q i) (q j) (eqn a0 p (e x u).2.2.1.1 (e y v).2.2.1.1 b).2
  have M := ForestJumpDiv.three R (q i) (q z) (eqn a0 p (e x u).2.2.1.1 (e y v).2.2.1.1 c).2
  unfold fee
  push_cast
  exact ForestJumpDiv.combine R L M

def Cost (f : ℕ → Sample n) (a : ℕ) (W : Finset ℕ) (r : ℕ → MapRow) :=
  ∀ y∈W, ∀ i j z : Arm n, ∀ A : Finset ℕ, A⊆W → y∉A →
    (∀ x∈A, Chain (F f a) (r x).first (r y).first i j ∧ Chain (F f a) (r x).first (r y).first i z) →
    ∀ H : ℕ, (∀ x∈insert y A, ∀ q∈insert y A,coord f a r i x≤coord f a r i q+H) →
    let D := fee (F f a) i j z
    let batches := ((insert y A).image (fun x => (r x).batch)).card
    A.card*D + (batches-1)*(tol n-D) ≤ H

theorem cost (a0 : 2^128≤n) (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (d : ∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f a (r x) (r y)) : Cost f a W r := by
  intro y v i j z A h ne m H small
  let D := fee (F f a) i j z
  let V := coord f a r i
  let b := fun x => (r x).batch
  have pos : 0<D := by unfold D fee StripTriStamp.radix;positivity
  have sub : insert y A ⊆ W := insert_subset v h
  have div (x) (X : x∈insert y A) : (D:ℤ) ∣ (V x:ℤ)-V y := by
    rcases mem_insert.mp X with rfl|u
    · simp
    exact StripPoolAny.multiple a0 p e (h u) v (m x u).1 (m x u).2
  have pack0 : charge (insert y A) b D (tol n) ≤ H := by
    refine StripPoolToll.pack (v:=V) _ ?_ small
    intro x X q Q N le
    have ns : V x ≠ V q := fun eq => N (inject p e i (sub X) (sub Q) eq)
    have t := dvd_sub (div q Q) (div x X)
    rw [sub_sub_sub_cancel_right] at t
    have l := Int.le_of_dvd (by omega : (0:ℤ)<(V q:ℤ)-V x) t
    refine ⟨by omega,?_⟩
    intro neq
    have ap := ((d x (sub X) q (sub Q)).2.2.2 neq i.1 i.2 i.1 i.2).1
    change ¬StripFuzzySpan.Around (V x) (V q) (tol n-1) at ap
    unfold StripFuzzySpan.Around at ap
    omega
  rw [charge,card_insert_of_notMem ne,Nat.add_sub_cancel] at pack0
  exact pack0


#print axioms locked
#print axioms eqn
#print axioms multiple
#print axioms cost
end
end StripPoolAny
