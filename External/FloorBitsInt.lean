import FloorBitsWitness

/-! Clear the dyadic denominators in the single-level obstruction. -/
namespace FloorBitsInt
open Finset FloorBits FloorClock GateTest

def delta (a b : ℕ) := a-b + (b-a)

def imbalance (A : Finset ℕ) (r : ℕ) :=
  ∑ u ∈ range (2^r), (delta (col A (r+1) u).card (col A (r+1) (u+2^r)).card)^2

theorem square (a b : ℕ) : ((delta a b:ℕ):ℝ)^2 = ((a:ℝ)-b)^2 := by
  unfold delta
  rcases le_total a b with t|t
  · rw [Nat.sub_eq_zero_of_le t,zero_add,Nat.cast_sub t]
    ring
  rw [Nat.sub_eq_zero_of_le t,add_zero,Nat.cast_sub t]

theorem ratio {h r : ℕ} (A : Finset ℕ) (l : r<h) :
    B A h r = (imbalance A r:ℝ)/(2:ℝ)^(2*h-r) := by
  have e : (2:ℝ)^(2*h-r) = ((2:ℝ)^(h-(r+1)))^2*(4*2^r) := by
    rw [show 2*h-r=(h-(r+1))*2+(2+r) by omega,pow_add,pow_mul,pow_add 2 2]
    norm_num
  rw [B,imbalance,e,Nat.cast_sum]
  conv_rhs => rw [←div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_pow,square,avg,avg,←sub_div,div_pow]

theorem cut {h r : ℕ} (A : Finset ℕ) (l : r<h) (C : ℕ) :
    (C:ℝ)*((r:ℝ)+1)*B A h r < 1 ↔ C*(r+1)*imbalance A r < 2^(2*h-r) := by
  rw [ratio A l,←mul_div_assoc,div_lt_one (by positivity)]
  exact_mod_cast Iff.rfl

def Test : Prop :=
  ∀ A C : ℕ, 0<A → 0<C → ∀ K : ℕ, ∃ h ≥ K, ∃ D ≥ limit h,
    ∀ r ∈ Ico (h/A) h, C*(r+1)*imbalance (misses h D) r < 2^(2*h-r)

theorem criterion : Test ↔ ∀ x, 0<x → Converges x := by
  rw [←FloorBitsTail.oneLevel]
  constructor
  · intro t a c p q k
    obtain ⟨h,l,D,d,w⟩ := t a c p q k
    exact ⟨h,l,D,d,fun r m => (cut _ (mem_Ico.mp m).2 c).mpr (w r m)⟩
  intro t a c p q k
  obtain ⟨h,l,D,d,w⟩ := t a c p q k
  exact ⟨h,l,D,d,fun r m => (cut _ (mem_Ico.mp m).2 c).mp (w r m)⟩

#print axioms ratio
#print axioms criterion
end FloorBitsInt
