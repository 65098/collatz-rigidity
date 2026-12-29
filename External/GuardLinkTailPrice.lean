import GuardLinkTailClean
namespace GuardLinkTailPrice
open ForestGateFamily IslandPortRatioFutureScale ForestSharpEdge GuardLinkTailClean IslandPortRatioRelayDrop
def expn (n : ℕ) := 29079*height n/100000
def edge (n : ℕ) := height n+2*(height n/2)
theorem price {n : ℕ} (a : 2^128≤n) :
    stop n≤expn n ∧ 2^expn n+cost (2^expn n+1) (Coord n) (5*height n-edge n)≤2^(2908*height n/10000) := by
  obtain ⟨u,v,w⟩ := bounds a
  have h := ForestReversePrice.cap a
  have d : 8≤E n := by unfold E;omega
  have b : height n+1≤2^E n := by unfold IslandPortRatioDirectCost.ticks at v;omega
  constructor
  · unfold expn;omega
  have c : Fintype.card (Coord n)≤2^(E n+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ w
  have l : 5*height n-edge n+1≤2^(E n+3) := by rw [pow_add];omega
  have k : 2^expn n+1≤2^(expn n+1) := by
    have := Nat.two_pow_pos (expn n)
    rw [pow_succ];omega
  have m := Nat.mul_le_mul (Nat.mul_le_mul k c) l
  rw [←pow_add,←pow_add] at m
  let r := expn n+1+(E n+1)+(E n+3)
  have t : 2^expn n≤2^r := Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  apply le_trans (b:=2^(r+1))
  · rw [pow_succ];unfold cost; unfold r at *;omega
  exact Nat.pow_le_pow_right (by decide) (by unfold r expn;omega)
#print axioms price
end GuardLinkTailPrice
