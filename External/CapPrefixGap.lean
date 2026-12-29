import CapPrefix

/-! On the final short suffix the lower prefix slope may be reduced
from 19/10 to 18/10. The latter still gives eight digits per ternary level. -/
namespace CapPrefix
open UnitWord UnitTail UnitBudget
noncomputable section

def relaxed (B : ℕ) (w : List ℕ) := ∀ j ≤ w.length, 18*j ≤ 10*((w.take j).sum+B)

theorem sum_ge {w : List ℕ} (h : ∀ a ∈ w, 0<a) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have p := h a (by simp)
    have b := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.sum_cons,List.length_cons]
    omega

theorem relax {V i n : ℕ} {w : List ℕ} (_l : 32 ≤ i)
    (a : n = depth i ∨ n = depth i + 1) (m : w ∈ table V i n) : relaxed 500 w := by
  obtain ⟨p,q⟩ := Finset.mem_filter.mp m
  obtain ⟨t,u⟩ := mem_cube.mp p
  obtain ⟨b,_,h⟩ := CapGood.form V i _ q
  intro j hj
  by_cases k : j ≤ i
  · have d := h j (k.trans b.ge)
    rw [List.take_take,min_eq_left k] at d
    omega
  have d := final_slow h
  have e := congrArg List.sum (List.take_append_drop i (w.take j))
  rw [List.sum_append,List.take_take,min_eq_left (by omega : i ≤ j)] at e
  have s := sum_ge (w:=(w.take j).drop i) (fun z hz =>
    (u z (List.mem_of_mem_take (List.mem_of_mem_drop hz))).1)
  rw [List.length_drop,List.length_take_of_le hj] at s
  unfold depth UnitBudget.k at a
  omega

theorem shrink {B i s : ℕ} (h : 18*i ≤ 10*(s+B)) :
    factor i s ≤ (13/15:ℝ)^i * 2^B := by
  rw [factor, div_le_iff₀ (by positivity), mul_assoc, ←pow_add, add_comm B s]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 10≠0)).mp
  calc
    _ = ((3:ℝ)^10)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((13/15:ℝ)^10 * 2^18)^i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((13/15:ℝ)^i)^10 * 2^(18*i) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 10 i]
    _ ≤ ((13/15:ℝ)^i)^10 * (2^(s+B))^10 := by
      rw [← pow_mul (2:ℝ),Nat.mul_comm (s+B) 10]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    _ = _ := by rw [mul_pow]

theorem final {B : ℕ} {w : List ℕ} (h : relaxed B w) :
    18*w.length ≤ 10*(w.sum+B) := by simpa using h w.length le_rfl
theorem relaxed_gap {B y : ℕ} {w : List ℕ} (p : legal y w) (h : relaxed B w) :
    0 ≤ (y:ℝ) - factor w.length w.sum * endpoint y w ∧
    (y:ℝ) - factor w.length w.sum * endpoint y w ≤
      4*2^B*(1-(13/15:ℝ)^w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [factor,endpoint,Competition.WordClock.decode]
  | append_singleton w a ih =>
    obtain ⟨u,d⟩ := step p
    have r : relaxed B w := by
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
    have m : factor w.length w.sum / (2:ℝ)^a ≤ (13/15:ℝ)^w.length * 2^B / 2 := by
      have c : 0<a := by
        simp only [legal,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Competition.WordClock.valid] at p
        exact p.1
      apply le_trans (div_le_div_of_nonneg_right (shrink (final r)) (by positivity))
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) c
    simp only [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton,eq]
    constructor
    · linarith only [l,div_nonneg (factor_pos w.length w.sum).le (show (0:ℝ)≤2^a by positivity)]
    rw [pow_succ]
    linarith only [b,m,show (0:ℝ) ≤ (13/15:ℝ)^w.length * 2^B by positivity]

theorem shape {V i n y : ℕ} {w : List ℕ} (l : 32 ≤ i)
    (a : n = depth i ∨ n = depth i + 1) (m : w ∈ table V i n) (h : legal y w) :
    w.length=n ∧ 0 ≤ (y:ℝ)-factor n w.sum * endpoint y w ∧
      (y:ℝ)-factor n w.sum * endpoint y w ≤ 4*2^500 ∧
      factor n w.sum ≤ (2:ℝ)^500 / 3^(n/8) := by
  have p := relax l a m
  have t := (mem_cube.mp (Finset.mem_filter.mp m).1).1
  obtain ⟨d,b⟩ := relaxed_gap h p
  have s := shrink (final p)
  rw [t] at d b s
  refine ⟨t,d,b.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))),s.trans ?_⟩
  have g : (13/15:ℝ)^n * 3^(n/8) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 13/15)
        (by norm_num) (show 8*(n/8) ≤ n by omega)) (by positivity))
    rw [pow_mul,←mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) g

#print axioms relax
#print axioms relaxed_gap
#print axioms shape
end
end CapPrefix
