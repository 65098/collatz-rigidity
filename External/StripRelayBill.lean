-- Lean 4.30.0-rc2. A single selection for variable additional clocks.
import StripRelayDrop
import StripRelayCore
namespace StripRelayBill
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioFutureScale
open GateTest StripRelayDrop Clock24 CrossScale FloorVisits
noncomputable section
variable {n c r : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ}

def price (n r : ℕ) := StripRelayArm.low r n+height n/50000
abbrev Index (n c : ℕ) := {d : Fin (height n+1) // IslandPortRatioRelayDrop.stop n≤d.val ∧ price n d.val≤c}
def gain (n c r : ℕ) := c-price n r

theorem short (a : 2^128≤n) (r : ℕ) :
    StripRelayPrice.fee r n + E n+1≤price n r := by
  have w : 1000000*((n+2)^6+1+(6*(n+2)+4)*(11*(n+1))+E n+1)≤1000001*(n+1)^6 := by
    have s : 100000000≤n := by omega
    clear a
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    unfold E
    ring_nf;omega
  have y := (bounds a).1
  have : 8≤E n := by unfold E;omega
  unfold price StripRelayPrice.fee StripRelayArm.width StripRelayArm.cut
  have g : StripRelayArm.low r n≤height n := by unfold StripRelayArm.low;omega
  have h := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
  unfold height at *
  omega

theorem budget (a : 2^128≤n) (l : 0<c) :
    (∑ d : Index n c,Fintype.card (StripRelayCode.Key d.val.val n)*2^(gain n c d.val.val))
      +2^(c-1) ≤ 2^c := by
  have p : Fintype.card (Index n c)≤2^E n := by
    apply (Fintype.card_subtype_le _).trans
    rw [Fintype.card_fin]
    have := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at this
    omega
  let N := ∑ d : Index n c,Fintype.card (StripRelayCode.Key d.val.val n)*2^(gain n c d.val.val)
  have t : 2^(E n+1)*N≤2^(E n)*2^c := by
    unfold N
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ (2^c) ?_).trans
    · rw [smul_eq_mul,card_univ]
      exact Nat.mul_le_mul_right _ p
    intro d _
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (StripRelayPrice.price _ _))).trans
    rw [←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := short a d.val.val
    have := d.property.2
    unfold gain
    omega
  rw [pow_succ,mul_assoc] at t
  have y := Nat.le_of_mul_le_mul_left t (Nat.two_pow_pos _)
  have z : 2^c=2^(c-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel l]
  change N+_≤_
  omega
#print axioms budget
end
end StripRelayBill

