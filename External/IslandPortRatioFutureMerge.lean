-- Lean 4.30.0-rc2. Adapt ForestLotMerge to one deterministic B-clock for all coordinates.
import IslandPortRatioFutureDrop
import ForestFiberCore
namespace IslandPortRatioFutureMerge
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioFutureCost
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid IslandPortRatioDirectDigits
open GuardDualTable GuardDualSlope Finset Classical Filter GateTest Clock24 CrossScale
noncomputable section
variable {n : ℕ}
abbrev Coord (n : ℕ) := Fin (n+1) × Bool
def start (D : ℕ → Data n) (j : Coord n) (i : ℕ) := out (D i) j.1 j.2
def Merge (D : ℕ → Data n) :=
  ∃ U⊆range (sizeN n),2^(994*height n/1000)<U.card ∧ ∀ j : Coord n,∀ i∈U,
    run (start D j i) (height n)≤2^(793*height n/1000) ∧
      2^(201*height n/1000)<(U.filter fun k =>
        run (start D j k) (height n)=run (start D j i) (height n) ∧
        odds (start D j k) (height n)=odds (start D j i) (height n)).card
theorem room (a : 2^128≤n) :
    (n+1)*2*((height n+1)*(2^(793*height n/1000)+1)+1)*2^(201*height n/1000)
      +2^(994*height n/1000)<sizeN n := by
  obtain ⟨d,t,u⟩ := bounds a
  have l : height n+1≤2^E n := by unfold IslandPortRatioDirectCost.ticks at t;omega
  have e : 8≤E n := by unfold E;omega
  let K := 2^(793*height n/1000)
  have v : (height n+1)*(K+1)+1≤2^E n*(K*4) := by
    have p := Nat.mul_le_mul_right (K+1) l
    have w : 0<K := Nat.two_pow_pos _
    nlinarith [Nat.two_pow_pos (E n)]
  have g := Nat.mul_le_mul_right (2^(201*height n/1000)) (Nat.mul_le_mul (Nat.mul_le_mul_right 2 u) v)
  apply lt_of_le_of_lt (Nat.add_le_add_right g _) 
  unfold K
  rw [show 4=2^2 by decide,←pow_succ,←pow_add,←pow_add,←pow_add,←pow_add]
  apply lt_of_lt_of_le _ (many a)
  let m := height n-StripPreSpan.g n-5*E n-11-2
  have h : 2^m+2^m<2^(height n-StripPreSpan.g n-5*E n-11) := by
    rw [←two_mul,←pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by unfold m StripPreSpan.g;omega)
  apply lt_of_le_of_lt _ h
  apply Nat.add_le_add <;> apply Nat.pow_le_pow_right (by decide) <;> unfold m StripPreSpan.g <;> omega
theorem merge (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (h : ∀ i<sizeN n,Stable (D i)) : Merge D := by
  let V := range (sizeN n)
  let B := height n
  let R := fun j i => run (start D j i) B
  let Q := fun j i => odds (start D j i) B
  let Y := fun j i => Q j i+(B+1)*R j i
  have small (j) (i) (I : i∈V) : R j i≤2^(793*B/1000) :=
    IslandPortRatioFutureDrop.drop a (h i (mem_range.mp I) j.1 j.2)
      (mem_Ioc.mp (StripPoolFour.inside a (p.1 i (mem_range.mp I)).1 j.1 j.2)).2
  have q (j i) : Q j i≤B := ForestGateFiber.oddCount ..
  have box (j) (i) (I : i∈V) : Y j i≤(B+1)*(2^(793*B/1000)+1) := by
    rw [mul_add,mul_one,add_comm]
    exact Nat.add_le_add (q j i |>.trans (Nat.le_succ _)) (Nat.mul_le_mul_left _ (small j i I))
  obtain ⟨U,u,l,c⟩ := ForestFiberCore.core V Y _ (2^(201*B/1000))
    (r:=2^(994*B/1000)) box (by simpa [V,Coord,B] using room a)
  refine ⟨U,u,l,?_⟩
  intro j i I
  refine ⟨small j i (u I),(c j i I).trans_le (card_le_card ?_)⟩
  intro k K
  obtain ⟨t,e⟩ := mem_filter.mp K
  apply mem_filter.mpr
  change Q j k+(B+1)*R j k=Q j i+(B+1)*R j i at e
  have m : R j k=R j i := by
    rcases lt_trichotomy (R j k) (R j i) with w|w|w
    · have := Nat.mul_le_mul_left (B+1) (show R j k+1≤R j i from w)
      rw [mul_add,mul_one] at this;have := q j k;omega
    · exact w
    have := Nat.mul_le_mul_left (B+1) (show R j i+1≤R j k from w)
    rw [mul_add,mul_one] at this;have := q j i;omega
  rw [m] at e
  exact ⟨t,m,Nat.add_right_cancel e⟩
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      IslandPortRatioFutureMenu.Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧
        (∀ i<sizeN n,Stable (D i)) ∧ Digits D k ∧ Merge D := by
  apply (IslandPortRatioFutureMenu.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d⟩
  exact ⟨a,k,b,p,q,e,D,o,h,d,merge a.1 o h⟩
#print axioms forced
end
end IslandPortRatioFutureMerge
