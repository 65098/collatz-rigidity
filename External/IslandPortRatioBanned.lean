-- Lean 4.30.0-rc2. Entire missing run of clock matches determined by the pivot gap alone.
import IslandPortRatioAnnulus
namespace IslandPortRatioBanned
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioAnnulus GuardDualTable
open GuardLinkFan GuardLinkSuffix StripTriStamp StripGateClock ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
variable {z v w d s : ℕ} {P Q : Port n}
theorem apart (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z w Q)
    (lo : (2:ℤ)^s≤|(v:ℤ)-w|) (hi : |(v:ℤ)-w|<(2:ℤ)^(s+1))
    (m : d+5≤s) (u : s+4≤d+gap ((n+2)^6)) (M : Link P Q (F.h k+d)) :
    Disjoint (lows P) (lows Q) := by
  by_contra b
  obtain ⟨y,t,o⟩ := not_disjoint_iff.mp b
  obtain ⟨x,p,rfl⟩ := mem_image.mp t
  obtain ⟨x',q,e⟩ := mem_image.mp o
  have c := either a g f p q e.symm (Nat.le_add_right _ _) M
  rw [Nat.add_sub_cancel_left] at c
  rcases c with l|l
  · have r := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) m
    rw [pow_add] at r
    have : (1:ℤ)≤2^d := one_le_pow₀ (by decide)
    linarith
  have i := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) u
  rw [pow_add,pow_add] at i
  unfold radix at l
  push_cast at l
  rw [pow_add] at l
  rw [pow_succ] at hi
  have j0 : (1:ℤ)≤2^s := one_le_pow₀ (by decide)
  have r := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show d≤s by omega)
  linarith only [i,l,hi,j0,r]
#print axioms apart
end
end IslandPortRatioBanned
