-- Lean 4.30.0-rc2. Finite, computable integer normalization of the strip criterion.
import GuardArmStrip
namespace GuardArmMeter
open GuardArmStrip GateTest Filter PrimitiveRoots WordCover

def count (T L h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count T L h n + if 2^h≤n ∧ Strip T L n then 1 else 0

def meter (T L : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 2*meter T L h + count T L h (2*2^h)

def pass (C T L : ℕ) : Bool := decide (meter T L (T+2)≤C*2^(T+1))

theorem countEq (T L h n : ℕ) :
    count T L h n=tally (fun x => 2^h≤x ∧ Strip T L x) n := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,ih,OddCharge.bill]
    by_cases f : 2^h≤n ∧ Strip T L n <;> simp [bit,f]

theorem meterEq (T L h : ℕ) : (meter T L (h+1):ℝ)=2^h*mass T L (h+1) := by
  induction h with
  | zero => simp [meter,mass,countEq]
  | succ h ih =>
    rw [meter,Nat.cast_add,Nat.cast_mul,ih,countEq]
    unfold mass
    rw [Finset.sum_range_succ _ (h+1),mul_add,mul_div_cancel₀ _ (by positivity)]
    push_cast
    rw [pow_succ' (2:ℝ) h,mul_assoc]

theorem passEq (C T L : ℕ) : pass C T L=true ↔ total T L≤(C:ℝ) := by
  unfold pass
  rw [decide_eq_true_eq,← Nat.cast_le (α:=ℝ),meterEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm (C:ℝ),mul_le_mul_iff_right₀ (by positivity)]
  rfl

theorem finite : (∀ x, 0<x → Converges x) ↔
    ∃ C : ℕ, ∀ H : ℕ, ∃ T≥H, ∃ L : ℕ, pass C T L=true := by
  constructor
  · intro a
    refine ⟨0,fun H => ?_⟩
    obtain ⟨L,g⟩ := (extinct a H).exists
    exact ⟨H,le_rfl,L,(passEq _ _ _).mpr (by simp [g])⟩
  rintro ⟨C,f⟩ x p
  by_contra b
  obtain ⟨H,w⟩ := eventually_atTop.1 (uniform ⟨x,p,b⟩ (C:ℝ))
  obtain ⟨T,l,L,e⟩ := f H
  exact (w T l L).not_ge ((passEq _ _ _).mp e)

#print axioms finite
end GuardArmMeter
