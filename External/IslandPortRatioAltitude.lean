-- Lean 4.30.0-rc2. Every actual column limits spacing at the right bottom port.
import IslandPortRatioScales
namespace IslandPortRatioAltitude
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioAnnulus GuardDualTable
open GuardLinkFan GuardLinkSuffix StripTriStamp StripGateClock ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
variable {z v w b e s : ℕ} {P Q : Port n}
theorem heightBound (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (p : b∈lows P) (q : e∈lows P) (d : b≠e) (c : Col n) :
    (2:ℤ)^((P.D P.i).h c)*((radix n:ℤ)-2) ≤
    8*2^(F.h k)*(|(b:ℤ)-e|+2) := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp p
  obtain ⟨y,o,rfl⟩ := mem_image.mp q
  have A : Valid P x := ⟨g.1.1.1.1,g.2.1,m⟩
  have B : Valid P y := ⟨g.1.1.1.1,g.2.1,o⟩
  let T : Link P P ((P.D P.i).h c) := ⟨c,c,true,true,rfl,rfl,rfl⟩
  have u : ¬Equal T x y := by
    intro h
    change ((P.D x).v c:ℤ)-(P.D P.i).v c=((P.D y).v c:ℤ)-(P.D P.i).v c at h
    have r0 := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 c c).2
    exact d (congrArg (low P) (r0 m o (by change (P.D x).v c=(P.D y).v c;omega)))
  have l := (far a A B T u).trans (reverse a A B (bottom g g))
  change _ ≤ 8*2^(F.h k)*(|((low P x:ℤ)-(P.D P.i).v P.c)-((low P y:ℤ)-(P.D P.i).v P.c)|+2) at l
  rwa [sub_sub_sub_cancel_right] at l

theorem logBound (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (p : b∈lows P) (q : e∈lows P) (d : b≠e) (c : Col n)
    (h : |(b:ℤ)-e|<(2:ℤ)^(s+1)) :
    (P.D P.i).h c+gap ((n+2)^6)≤F.h k+s+3 := by
  have m := heightBound a g p q d c
  have u : (2:ℤ)^(gap ((n+2)^6)+1) ≤ (radix n:ℤ)-2 := by
    unfold radix
    push_cast
    rw [pow_succ _ (gap _+1),pow_succ]
    have := one_le_pow₀ (n:=gap ((n+2)^6)) (show (1:ℤ)≤2 by decide)
    omega
  have z0 := (mul_le_mul_of_nonneg_left u (show (0:ℤ)≤2^((P.D P.i).h c) by positivity)).trans m
  rw [← pow_add] at z0
  by_contra! y
  have f := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide)
    (show F.h k+s+5≤(P.D P.i).h c+(gap ((n+2)^6)+1) by omega)
  rw [pow_add,pow_add] at f
  rw [pow_succ] at h
  have t : |(b:ℤ)-e|+2<4*(2:ℤ)^s := by
    have := one_le_pow₀ (n:=s) (show (1:ℤ)≤2 by decide)
    omega
  linarith only [z0,f,mul_lt_mul_of_pos_left t (show (0:ℤ)<2^(F.h k) by positivity)]
#print axioms logBound
end
end IslandPortRatioAltitude
