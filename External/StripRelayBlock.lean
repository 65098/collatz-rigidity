import StripRelayLocal
import StripCoupledBeyond
import IslandPortRatioRelayAfter
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayBlock
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical GuardClockTail
noncomputable section
variable {n z b t k i m r : ℕ}

open StripRelayClock StripRelayLocal IslandPortRatioFutureScale
theorem tiny (a : 2^128≤n) : 1000000*width n≤height n := by
  have d := (bounds a).1
  have u := (bounds a).2.1
  have y : 8≤E n := by unfold E;omega
  have k : IslandPortRatioRelayFiber.steps (height n)≤2^E n := by
    unfold IslandPortRatioRelayFiber.steps IslandPortRatioDirectCost.ticks at *;omega
  have v : height n+1≤2^E n := by unfold IslandPortRatioDirectCost.ticks at u;omega
  have h : level n≤2^(10*E n+7) := by
    have r : level n=4*IslandPortRatioRelayFiber.steps (height n)^3*(height n+1)*
        IslandPortRatioFutureCost.level n := by
      unfold level fee IslandPortRatioFutureCost.level;ring
    rw [r]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left k 3)) v)
      (bank a).1).trans
    rw [show 4=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0<level n := by
    unfold level fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
    repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact Nat.succ_pos _
  have j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le p.ne').trans h)
  clear * - j d y
  unfold width
  omega

def Ready (n z : ℕ) := z∈shell n ∧ IslandPortRatioFutureCost.Regular n z ∧ z∉blocked n
def Space (n t r : ℕ) := width n+r+(t-height n)≤79*height n/100

theorem path (z t i : ℕ) (v : i≤t) : run z i ≤ 2^(t-i)*run z t := by
  induction t, v using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    apply ih.trans
    rw [show j+1-i=j-i+1 by omega,pow_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [run];unfold T;split <;>omega

theorem high (a : 2^128≤n) (g : Ready n z) (c : Space n t r) :
    ∀ i≤t,2^(width n+r)<run z i := by
  intro i I
  let j := min i (height n)
  have v : 2^(79*height n/100)<run z j := by
    by_contra! e
    exact (min_le_right ..).not_gt (IslandPortRatioRelayAfter.late a g.2.1 g.1 le_rfl e)
  have u := v.trans_le (path z i j (min_le_left ..))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(i-j))
  rw [←pow_add]
  apply lt_of_le_of_lt _ u
  apply Nat.pow_le_pow_right (by decide)
  unfold Space at c
  unfold j;omega

theorem grid (a : 2^128≤n) (g : Ready n z) (c : Space n t r) (p : width n≤r) :
    13*r ≤ 32*odds (run z t) r ∧ 32*odds (run z t) r ≤ 19*r :=
  localOdds g.1 g.2.2 (by unfold Space at c;omega) (high a g c) p

theorem noFreeze (a : 2^128≤n) (g : Ready n z)
    (c : t≤height n+78*height n/100) (p : width n≤r) :
    run z t%2^r≠0 := by
  intro e
  have := tiny a
  have v := (grid a g (show Space n t (width n) by unfold Space;omega) le_rfl).1
  rw [StripCoupledLift.idle e p] at v
  have := positive n
  omega

theorem noModel {j x : ℕ} (a : 2^128≤n) (h : height n=40000*j+1) (l : 0<j) :
    ¬Ready n (StripCoupledWide.X j x) := by
  intro g
  have := tiny a
  have e := noFreeze a g (t:=0) (by omega) (by omega : width n≤4*j)
  change StripCoupledWide.X j x%2^(4*j)≠0 at e
  apply e
  exact Nat.mod_eq_zero_of_dvd (dvd_add (Nat.pow_dvd_pow 2 (by omega : 4*j≤40000*j)) (dvd_mul_right ..))

#print axioms grid
#print axioms noFreeze
#print axioms noModel
end
end StripRelayBlock
