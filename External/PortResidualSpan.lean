-- Lean 4.30.0-rc2. Simultaneous accounting at all depths of a block.
import PortResidualBand
namespace PortResidualSpan
open Finset Classical WordClasses CrossScale Clock24 FoldShell HeightGain
open CentralSupport CoverProgress TernaryBand
noncomputable section
variable {d s H y c : ℕ}

open PortResidualBand
variable {l r m : ℕ}
def active (s y d : ℕ) := y∈layer d (2*2^d) s
def visit (l r s y : ℕ) := (Icc l r).filter (active s y)
def first (s y d : ℕ) := (y,s)∈keys d (2^d) (2^d)
theorem lift (e : first s y d) (a : d≤r) : first s y r := by
  obtain ⟨i,I,g⟩ := (present ..).mp e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le a
  refine (present ..).mpr ⟨2^v*i,?_,?_⟩
  · rw [pow_add,mul_comm (2^d)];exact Nat.mul_lt_mul_of_pos_left I (by positivity)
  rw [pow_add,mul_comm (2^d),←mul_add]
  change key (d+v) (2^v*(2^d+i))=(y,s)
  unfold key
  rw [add_comm d v,shifted,ChargeLanding.splitOdds,(ClockLift.delay ..).1,
    (ClockLift.delay ..).2,zero_add]
  exact g
theorem interval (a : l≤d) (b : d≤r) (p : active s y l) (q : active s y r) : active s y d :=
  atLayer.mpr ⟨lift (atLayer.mp p).1 a,fun h => (atLayer.mp q).2
    (monoHeight (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) b)) h)⟩
theorem block (a : l≤d) (b : d≤r) : layer d (2*2^d) s ⊆ layer r (2*2^l) s := by
  intro y Y
  exact atLayer.mpr ⟨lift (atLayer.mp Y).1 b,fun h => (atLayer.mp Y).2
    (monoHeight (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a)) h)⟩
def frequency (c l r s y : ℕ) :=
  ((visit l r s y).filter fun d => CentralSupport.cost d s≤2*c*d).card
theorem centerRange (h : CentralSupport.cost d s≤2*c*d) (b : d≤r)
    (q : 2*c*r≤m*m) : d∈Icc (2*s-m) (2*s+m) := by
  have z := h.trans ((Nat.mul_le_mul_left _ b).trans q)
  have u : delta d s≤m := by
    by_contra! e
    exact z.not_gt (Nat.mul_self_lt_mul_self e)
  unfold delta at u
  exact mem_Icc.mpr (by omega)
theorem repeats (q : 2*c*r≤m*m) : frequency c l r s y≤2*m+1 := by
  apply le_trans (b:= (Icc (2*s-m) (2*s+m)).card)
  · apply card_le_card
    intro d D
    obtain ⟨g,h⟩ := mem_filter.mp D
    exact centerRange h (mem_Icc.mp (mem_filter.mp g).1).2 q
  rw [Nat.card_Icc];omega
#print axioms interval
#print axioms repeats
end
end PortResidualSpan
