-- Lean 4.30.0-rc2. Common-low differences and pivot differences occupy distinct height ranges.
import IslandPortRatioAltitude
namespace IslandPortRatioOutside
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioAltitude GuardDualTable
open GuardLinkFan GuardLinkSuffix StripTriStamp StripGateClock ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
variable {z v w b e s d : ℕ} {P Q : Port n}
theorem high (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (p : b∈lows P) (q : e∈lows P) (x : b≠e) (h : |(b:ℤ)-e|<(2:ℤ)^(s+1)) :
    F.h j+gap ((n+2)^6)≤F.h k+s+3 := by
  have m := logBound a g p q x P.a h
  have y : (P.D P.i).h P.a=F.h j := g.2.2.1.2.1
  rwa [y] at m

theorem outside (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (p : b∈lows P) (q : e∈lows P) (x : b≠e) (h : |(b:ℤ)-e|<(2:ℤ)^(s+1))
    (u : s+4≤d+gap ((n+2)^6)) : F.h j<F.h k+d := by
  have := high a g p q x h;omega

theorem large (a : 2^128≤n) (l : F.h k<F.h r) (m : F.h r+n/2≤F.h j)
    (g : Chosen F j r k L R z v P) (p : b∈lows P) (q : e∈lows P) (x : b≠e) :
    (2:ℤ)^(F.h r-F.h k+n/2+gap ((n+2)^6)-3)≤|(b:ℤ)-e| := by
  by_contra! e0
  let s := F.h r-F.h k+n/2+gap ((n+2)^6)-4
  have f : F.h r-F.h k+n/2+gap ((n+2)^6)-3=s+1 := by unfold s;omega
  rw [f] at e0
  have := high a g p q x e0
  unfold s at this;omega
theorem pivot (g : Chosen F j r k L R z v P) : v∈lows P :=
  mem_image.mpr ⟨P.i,g.2.1,g.2.2.2.2.1⟩

theorem side (a : 2^128≤n) (l : F.h k<F.h r) (m : F.h r+n/2≤F.h j)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    (p : b∈lows P) (q : b∈lows Q) (x : b≠v) :
    (b<v ∧ b<w) ∨ (v<b ∧ w<b) := by
  have u := large a l m g p (pivot g) x
  have t := distance a l g f .self (not_disjoint_iff.mpr ⟨b,p,q⟩)
  have r0 := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide)
    (show F.h r-F.h k+5≤F.h r-F.h k+n/2+gap ((n+2)^6)-3 by omega)
  have r1 := r0.trans u
  rw [pow_add] at r1
  have r2 : (1:ℤ)≤2^(F.h r-F.h k) := one_le_pow₀ (by decide)
  have e0 : |(v:ℤ)-w| < |(b:ℤ)-v| := by linarith only [t,r1,r2]
  rw [abs_lt] at e0
  rcases le_total (b:ℤ) v with c|c
  · rw [abs_of_nonpos (by omega : (b:ℤ)-v≤0)] at e0;omega
  rw [abs_of_nonneg (by omega : 0≤(b:ℤ)-v)] at e0;omega
#print axioms outside
#print axioms side
end
end IslandPortRatioOutside
