-- Lean 4.30.0-rc2. Absolute landing time alone determines odd count in a short real source interval.
import GuardLinkFlowStrong
namespace GuardLinkFlowClock
open ForestGateFamily FloorVisits Clock24 IslandPortGateDest ForestGateUniversal
open GuardLinkFlowAvoid StripGateClock StripTriStamp StripPreSpan StripPoolAfter
noncomputable section
variable {x y z v t b n H : ℕ}
theorem one (p : Landing (2^b) x z t) (q : Landing (2^b) y v t)
    (r : 0<t) (s : 16*t≤2^b) (l : 4*x≤5*y) : odds y t≤odds x t := by
  by_contra! e
  have L := (GuardPackSpace.line p rfl).2
  have D := (GuardPackSpace.line q rfl).1
  have m := Nat.pow_le_pow_right (by decide : 0<3) (show odds x t+1≤odds y t from e)
  rw [pow_succ] at m
  have F := Nat.mul_le_mul_right y m
  have G := Nat.mul_le_mul_left (3^odds x t) l
  have U := Nat.mul_lt_mul_of_pos_left (highSide p r) (Nat.two_pow_pos t)
  have V := Nat.mul_le_mul_left (2^t) q.2.1
  have B := Nat.mul_le_mul_left (2^t)
    ((Nat.mul_le_mul_left 16 (ForestGateFiber.oddCount x t)).trans s)
  linarith only [L,D,F,G,U,V,B,Nat.zero_le (2^t*2^b)]

def width (n H : ℕ) := H-height n+gap ((n+2)^6)+1
theorem scale (a : 2^128≤n) (h : InBlock H n) :
    16*(6*(n+2)^6)≤2^height n ∧ 4*2^width n H≤2^H ∧ radix n<tol n := by
  have l := high a
  have u := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at u
  have v : 6*(n+2)^6<2^gap ((n+2)^6) := Nat.lt_log2_self
  have r : height n ≤ H := by
    have := h.1
    unfold height;omega
  refine ⟨?_,?_,?_⟩
  · apply (Nat.mul_le_mul_left 16 v.le).trans
    rw [show 16=2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [show 4=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  unfold radix tol g
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem rigid (a : 2^128≤n) (h : InBlock H n)
    (p : Landing (2^height n) x z t) (q : Landing (2^height n) y v t)
    (r : 0<t) (s : t≤6*(n+2)^6) (X : 2^H≤x) (Y : 2^H≤y)
    (l : x≤y+2^width n H) (u : y≤x+2^width n H) :
    odds x t=odds y t ∧ ¬Strong n z v ∧ (z%radix n=v%radix n → z=v) := by
  obtain ⟨S,T,U⟩ := scale a h
  have f := (Nat.mul_le_mul_left 16 s).trans S
  have eq := le_antisymm (one q p r f (by omega)) (one p q r f (by omega))
  have d := GuardPackSpace.window p eq q rfl Y l
  have e := GuardPackSpace.window q eq.symm p rfl X u
  have o := (ForestGateFiber.oddCount x t).trans_lt (s.trans_lt
    (show 6*(n+2)^6<2^gap ((n+2)^6) from Nat.lt_log2_self))
  have w : height n+width n H-H=gap ((n+2)^6)+1 := by
    have := h.1
    unfold width height;omega
  rw [w,pow_succ] at d e
  have V : radix n=2^gap ((n+2)^6)*4 := by unfold radix;rw [pow_add];rfl
  refine ⟨eq,fun b => b.1 ⟨by omega,by omega⟩,?_⟩
  intro mod
  have b0 : 0<radix n := Nat.two_pow_pos _
  have z0 := Nat.mod_add_div z (radix n)
  have v0 := Nat.mod_add_div v (radix n)
  rcases lt_trichotomy (z/radix n) (v/radix n) with t0|t0|t0
  · have := Nat.mul_le_mul_left (radix n) (Nat.succ_le_iff.mpr t0)
    rw [Nat.mul_succ] at this;omega
  · rw [t0] at z0;omega
  have := Nat.mul_le_mul_left (radix n) (Nat.succ_le_iff.mpr t0)
  rw [Nat.mul_succ] at this;omega
#print axioms rigid
end
end GuardLinkFlowClock
