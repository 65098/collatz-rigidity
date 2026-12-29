-- Lean 4.30.0-rc2. The second phase starts strictly after the common B-clock.
import IslandPortRatioRelayChain
namespace IslandPortRatioRelayAfter
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioRelayDrop
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical
open IslandPortRatioFutureScale IslandPortRatioRelayChain
noncomputable section
variable {n z b t : ℕ}
theorem size (a : 2^128≤n) : stop n≤79*height n/100 := by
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
  unfold stop;omega
theorem late (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z∈shell n)
    (l : b≤79*height n/100) (e : run z t≤2^b) : height n<t := by
  by_contra! h
  have g := IslandPortRatioFutureLate.rate a r h
  have d := (StripPoolRates.room a).1
  have v : 2^(84*(odds z t/53))≤3^odds z t := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c := (Nat.mul_le_mul v (mem_Ioc.mp u).1.le).trans
      ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ e))
  rw [←pow_add,←pow_add] at c
  have m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  omega
theorem after (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z∈shell n)
    (w : z∉blocked n) (l : b≤79*height n/100) (p : stop n≤b) :
    ∃ t,0<t ∧ t≤4*height n ∧ Landing (2^b) (run z (height n)) (run z (height n+t)) t ∧
      clean n b (run z (height n+t)) ∧ run z (height n+t+b)≤2^(4*b/5) := by
  obtain ⟨t,T,L,c,d⟩ := every u w (by omega : b≤height n) p
  have v := late a r u l L.2.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v.le
  refine ⟨j,by omega,by omega,⟨(shifted ..).symm,L.2.1,?_⟩,c,d⟩
  intro i I
  rw [←shifted];exact L.2.2 _ (by omega)
#print axioms size
#print axioms after
end
end IslandPortRatioRelayAfter
