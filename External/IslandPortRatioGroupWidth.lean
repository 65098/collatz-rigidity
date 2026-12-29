-- Lean 4.30.0-rc2. Each fixed top slice and clock vector has a bounded endpoint diameter.
import IslandPortRatioGroupLayer
namespace IslandPortRatioGroupWidth
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical Filter GateTest CrossScale Clock24 FloorVisits StripPreSpan
noncomputable section
variable {n L : ℕ} {D G : Data n}
def capacity (n L : ℕ) := 2^(height n-L-g n+5)
theorem span (a : 2^128≤n) (p : Ok D) (q : Ok G) (s : GuardDualSync.same D G)
    (l : L≤GuardLinkMergeArm.low n)
    (e : X D 0/2^((n+1)^6-L)=X G 0/2^((n+1)^6-L)) :
    D.z 0≤G.z 0+tol n*capacity n L := by
  let k := (n+1)^6-L
  have x : X D 0≤X G 0+2^k := by
    have b := Nat.mod_add_div (X D 0) (2^k)
    rw [show X D 0 / 2^k=X G 0 / 2^k from e] at b
    have := Nat.mod_lt (X D 0) (Nat.two_pow_pos k)
    have := Nat.mod_add_div (X G 0) (2^k)
    omega
  have y : 2^G.h 0≤X G 0 := (data a q 0 false).1
  have m := (p.2 0).2.2.1
  have o : odds (X D 0) (D.m 0)=odds (X G 0) (G.m 0) := (s 0).2.2.2.1
  rw [(s 0).2.1] at m o
  have b := GuardPackSpace.window m o (q.2 0).2.2.1 rfl y x
  have t := (StripPoolRates.room a).1
  have h := (q.2 0).1.1
  have le : height n≤(n+1)^6 := Nat.div_le_self _ _
  have d : height n+k-G.h 0≤height n-L := by
    unfold k;change (n+1)^6+1≤G.h 0 at h ;unfold GuardLinkMergeArm.low at l;omega
  have w : odds (X G 0) (G.m 0)≤2^(height n-L) := by
    apply (ForestGateFiber.oddCount ..).trans
    apply (show G.m 0≤6*G.h 0 from (q.2 0).2.2.2.2.1).trans
    have u := (StripPreSpan.size a (q.2 0).1).2.2.2
    apply (Nat.le_succ _).trans (u.trans _)
    apply Nat.pow_le_pow_right (by decide)
    unfold g;unfold GuardLinkMergeArm.low at l;omega
  have c : 2^(height n-L)+2^(height n-L)≤tol n*capacity n L := by
    unfold tol capacity
    rw [←two_mul,←pow_succ',←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold g;omega
  have := Nat.pow_le_pow_right (by decide : 0<2) d
  omega
#print axioms span
end
end IslandPortRatioGroupWidth
