import UnitWord

/-! The prefix lower bound localizes all inverse endpoints with a shared
word length and total exponent in a single real interval. -/
namespace UnitWord
open Finset Competition.WordClock
noncomputable section

def slow (B : ℕ) (w : List ℕ) : Prop :=
  ∀ j ≤ w.length, 19*j ≤ 10*((w.take j).sum+B)

def factor (i s : ℕ) : ℝ := 3^i / (2:ℝ)^s

theorem factor_pos (i s : ℕ) : 0 < factor i s := by unfold factor; positivity

theorem final_slow {B : ℕ} {w : List ℕ} (h : slow B w) :
    19*w.length ≤ 10*(w.sum+B) := by
  simpa using h w.length le_rfl

theorem shrink {B i s : ℕ} (h : 19*i ≤ 10*(s+B)) :
    factor i s ≤ (6/7:ℝ)^i * 2^B := by
  rw [factor, div_le_iff₀ (by positivity), mul_assoc, ←pow_add, add_comm B s]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10≠0)).mp
  calc
    _ = ((3:ℝ)^10)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((6/7:ℝ)^10 * 2^19)^i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((6/7:ℝ)^i)^10 * 2^(19*i) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 10 i]
    _ ≤ ((6/7:ℝ)^i)^10 * (2^(s+B))^10 := by
      rw [← pow_mul (2:ℝ),Nat.mul_comm (s+B) 10]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    _ = _ := by rw [mul_pow]

theorem precision {B i s q : ℕ} (h : 19*i ≤ 10*(s+B)) (a : 8*q ≤ i) :
    factor i s * 3^q ≤ 2^B := by
  have e : (6/7:ℝ)^i * 3^q ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num) a)
      (by positivity))
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (shrink h) (by positivity))
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) e

theorem step {y a : ℕ} {w : List ℕ} (h : legal y (w ++ [a])) :
    legal y w ∧ 2^a * endpoint y w = 3 * endpoint y (w ++ [a]) + 1 := by
  simp only [legal,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,valid] at h
  exact ⟨h.2.2, by
    simp only [endpoint,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,decode,undo]
    omega⟩

theorem gap {B y : ℕ} {w : List ℕ} (p : legal y w) (h : slow B w) :
    0 ≤ (y:ℝ) - factor w.length w.sum * endpoint y w ∧
    (y:ℝ) - factor w.length w.sum * endpoint y w ≤
      4*2^B*(1-(6/7:ℝ)^w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [factor,endpoint,decode]
  | append_singleton w a ih =>
    obtain ⟨u,d⟩ := step p
    have r : slow B w := by
      intro j e
      rw [← List.take_append_of_le_length (l₂:=[a]) e]
      exact h j (by simp;omega)
    obtain ⟨l,b⟩ := ih u r
    have z : (2:ℝ)^a * endpoint y w = 3 * (endpoint y (w ++ [a]) : ℝ) + 1 :=
      by exact_mod_cast d
    have eq : factor (w.length+1) (w.sum+a) * endpoint y (w ++ [a]) =
        factor w.length w.sum * endpoint y w - factor w.length w.sum / (2:ℝ)^a := by
      unfold factor
      rw [pow_succ,pow_add]
      field_simp
      linear_combination -z
    have m : factor w.length w.sum / (2:ℝ)^a ≤ (6/7:ℝ)^w.length * 2^B / 2 := by
      have c : 0<a := by
        simp only [legal,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,valid] at p
        exact p.1
      apply le_trans (div_le_div_of_nonneg_right (shrink (final_slow r)) (by positivity))
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) c
    simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton,eq]
    constructor
    · linarith only [l,div_nonneg (factor_pos w.length w.sum).le (show (0:ℝ)≤2^a by positivity)]
    rw [pow_succ]
    linarith only [b,m,show (0:ℝ) ≤ (6/7:ℝ)^w.length * 2^B by positivity]
#print axioms precision
#print axioms gap
end
end UnitWord
