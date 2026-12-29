-- Lean 4.30.0-rc2. A deterministic precision per column, without losing any row.
import StripPoolSelect
import ForestQuietLex
namespace StripPoolHeight
open ForestGateFamily ForestPoolPairs GuardLinkPoolPhase GuardLinkJump GuardLinkJumpSafe
open GuardLinkJumpChain GuardLinkJumpBox GuardLinkQuietOrder StripTriStamp
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay GuardLinkWordBand
open Finset Classical
noncomputable section
variable {n d w O T : ℕ} {P Q R : Pair n} {x y X Y : ℕ} {i j : Arm n} {z t u : ℤ}
def Room (P : Pair n) (i : Arm n) (d : ℕ) :=
  (n+1)^6+(d+1) ≤ (row P).h i.1
def Gap (P : Pair n) (x y : ℕ) (z : ℤ) :=
  ∃ (Q R : Pair n) (X Y : ℕ), word (atRow P x)=word (atRow Q X) ∧
    word (atRow P y)=word (atRow R Y) ∧ z=StripPoolCross.coord Q R X Y
theorem self (P : Pair n) (x y) : Gap P x y (diff P x y) := ⟨P,P,x,y,rfl,rfl,rfl⟩
theorem range (p : Gap P x y z) (q : Gap P x y t) :
    |z-t|<(2:ℤ)^(cut n+1) := by
  obtain ⟨A,B,a,b,l,r,rfl⟩ := p
  obtain ⟨C,D,c,d,g,h,rfl⟩ := q
  have m := abs_lt.mp (window (l.symm.trans g))
  have w := abs_lt.mp (window (r.symm.trans h))
  rw [abs_lt,pow_succ]
  unfold delta at m w
  unfold StripPoolCross.coord
  omega

theorem slope (a0 : 2^128≤n) (p : real P) (h : Room P i d) :
    (a P i.1 i.2:ℤ)*2^(d+(cut n+1))≤m P i.1 i.2 := by
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have v : a P i.1 i.2*2^(row P).h i.1≤m P i.1 i.2*2^height n := by
    rcases i with ⟨j,b⟩
    cases b
    · exact (ForestCoreSlope.left a0 ok j).2
    exact (ForestCoreSlope.right a0 ok j).2
  suffices l : a P i.1 i.2*2^(d+(cut n+1))≤m P i.1 i.2 by exact_mod_cast l
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
  rw [mul_assoc,←pow_add]
  apply le_trans _ v
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold Room at h
  unfold cut height
  omega

theorem tightGap (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (h : Room P i d) (b : Gap P x y z) (c : Gap P x y t) :
    tight (slot P x y i.1 i.2) z t (2^d) (radix n) := by
  constructor
  · have A := (slot P x y i.1 i.2).ha
    rw [abs_mul,abs_of_pos A,mul_left_comm]
    have l := mul_lt_mul_of_pos_left (range b c) (by positivity : (0:ℤ)<2^d)
    rw [←pow_add] at l
    exact (mul_lt_mul_of_pos_left l A).trans_le (slope a0 p h)
  have H := congrArg Prod.snd ((info p v i.1).2.trans (info p s i.1).2.symm)
  have q : Nat.ModEq (radix n) (value P i.1 i.2 y) (value P i.1 i.2 x) := by
    rcases i with ⟨j,a⟩
    cases a
    · exact congrArg (fun v : Tag => v.2.2.1) H
    exact congrArg (fun v : Tag => v.2.2.2) H
  exact Nat.modEq_iff_dvd.mp q

theorem fewLow (p : real P) (d : ℕ) :
    (univ.filter fun j : Col n => ¬Room P (j,false) d).card≤d := by
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  apply le_trans _ (card_range d).le
  apply card_le_card_of_injOn (fun j => (row P).h j-((n+1)^6+1))
  · intro j J
    have e := (mem_filter.mp J).2
    change ¬(n+1)^6+(d+1)≤(row P).h j at e
    apply mem_range.mpr
    have := (ok.2 j).1.1
    dsimp
    omega
  intro j _ l _ e
  have := (ok.2 j).1.1
  have := (ok.2 l).1.1
  apply ok.1
  dsimp at e
  omega
#print axioms range
#print axioms slope
#print axioms tightGap
#print axioms fewLow
end
end StripPoolHeight
