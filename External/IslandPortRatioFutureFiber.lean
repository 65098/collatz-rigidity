-- Lean 4.30.0-rc2. Exact endpoint, no tol loss.
import IslandPortRatioFutureTail
namespace IslandPortRatioFutureFiber
open ForestGateFamily ForestGateUniversal StripPreSpan Finset Classical CrossScale Clock24
open GuardDualTable StripNearTest FloorVisits IslandPortRatioDirectCost
noncomputable section
variable {n h r z x y t : ℕ}
def widthE (n h : ℕ) := 2^(h+2-height n)*ticks n
theorem pull (a : 2^128≤n) (b : InBlock h n) (u : z∈shell n)
    (p : Landing (2^height n) (x+r) z t) (q : Landing (2^height n) (y+r) z t)
    (e : odds (x+r) t=odds (y+r) t) (d : t<ticks n) (v : y+r≤2^(h+1)) :
    y<x+widthE n h := by
  have A := GuardPackSpace.line p e
  have B := GuardPackSpace.line q rfl
  have g : z*(y+r)≤z*(x+r)+(y+r)*odds (y+r) t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right (y+r) A.2,Nat.mul_le_mul_right (x+r) B.1]
  have m := (StripPreSpan.size a b).2.1
  have w : 2^(h+1)≤z*2^(h+2-height n) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (mem_Ioc.mp u).1.le)
    rw [←pow_add]
    have := (StripPoolRates.room a).1
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : (y+r)*odds (y+r) t<z*widthE n h := by
    unfold widthE
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (v.trans w)).trans_lt
      (Nat.mul_lt_mul_of_pos_left ((ForestGateFiber.oddCount ..).trans_lt d)
        ((Nat.two_pow_pos _).trans_le w))
  apply Nat.lt_of_mul_lt_mul_left (a:=z)
  linarith only [g,c]
def fiber (n h r z t s : ℕ) := (range (2^(h+1))).filter fun x =>
  x+r≤2^(h+1) ∧ Landing (2^height n) (x+r) z t ∧ odds (x+r) t=s
theorem count (a : 2^128≤n) (b : InBlock h n) (u : z∈shell n)
    (d : t<ticks n) (s : ℕ) : (fiber n h r z t s).card≤widthE n h := by
  let A := fiber n h r z t s
  rcases A.eq_empty_or_nonempty with g|g
  · rw [show fiber n h r z t s=∅ from g];simp
  let i := A.min' g
  have m := (mem_filter.mp (show i∈fiber n h r z t s from min'_mem _ g)).2
  have f : A⊆Ico i (i+widthE n h) := by
    intro k w
    obtain ⟨_,l,e,o⟩ := mem_filter.mp w
    exact mem_Ico.mpr ⟨min'_le _ _ w,pull a b u m.2.1 e (m.2.2.trans o.symm) d l⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card f
#print axioms count
end
end IslandPortRatioFutureFiber
