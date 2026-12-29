import FloorBitsGap

/-! Total dyadic energy and its exact integral certificate. -/
namespace FloorEnergy
open Finset FloorClock FloorZeroOne FloorBits GateTest Filter
noncomputable section

def total (h : ℕ) := ∑ r ∈ range h, B (misses h (limit h)) h r

theorem exactRatio (h : ℕ) :
    total h = ((m h*(2^h-m h):ℕ):ℝ)/((2:ℝ)^h)^2 := by
  rw [total,FloorBits.total (show misses h (limit h) ⊆ Q3ShellCount.box h from filter_subset ..),
    Nat.cast_mul,Nat.cast_sub (bound h),Nat.cast_pow,Nat.cast_ofNat,m]
  field_simp

theorem cut (C h : ℕ) : (C:ℝ)*total h < 1 ↔ C*m h*(2^h-m h)<(2^h)^2 := by
  rw [exactRatio,←mul_div_assoc,div_lt_one (by positivity),Nat.mul_assoc]
  exact_mod_cast Iff.rfl

theorem criterion :
    (∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∃ h ≥ K, total h < ε) ↔
      ∀ x, 0<x → Converges x := by
  rw [←FloorZeroOne.criterion]
  constructor
  · intro t C K
    obtain ⟨h,l,e⟩ := t (1/((C:ℝ)+1)) (by positivity) K
    rw [lt_div_iff₀ (by positivity)] at e
    refine ⟨h,l,(cut C h).mp ?_⟩
    have p : 0 ≤ total h := by rw [exactRatio]; positivity
    linarith only [e,p]
  intro t ε p K
  obtain ⟨C,q⟩ := exists_nat_gt (1/ε)
  obtain ⟨h,l,e⟩ := t C K
  refine ⟨h,l,?_⟩
  have u := (div_lt_iff₀ p).mp q
  exact lt_of_mul_lt_mul_left (((cut C h).mpr e).trans u) (Nat.cast_nonneg _)

#print axioms criterion
end
end FloorEnergy
