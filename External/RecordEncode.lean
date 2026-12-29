import RecordBound
import PlasmaLarge

/-! Actual Syracuse paths in inverse order. -/
namespace RecordEncode
open Finset Q1Retention PeriodSpine UnitWord Competition.WordClock
noncomputable section
variable {x : ℕ}

def digit (x : ℕ) := if a : x%2=1 then Classical.choose (PlasmaLarge.digit a) else 1

theorem digit_spec (a : x%2=1) : 0 < digit x ∧ 2^digit x * S x = 3*x+1 := by
  rw [digit,dif_pos a]
  exact Classical.choose_spec (PlasmaLarge.digit a)

def word (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => digit (S^[n] x) :: word x n

theorem length (x n : ℕ) : (word x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word,ih]

theorem positive (a : x%2=1) (n : ℕ) : ∀ d ∈ word x n, 0<d := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|u
    · exact (digit_spec (oddIter (by omega) a n)).1
    exact ih _ u

theorem add (x t r : ℕ) :
    word x (t+r) = word (S^[t] x) r ++ word x t := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    rw [←Nat.add_assoc,word,word.eq_2,ih,Nat.add_comm t r,
      Function.iterate_add_apply,List.cons_append]

theorem path (a : x%2=1) (n : ℕ) : Path x (word x n).reverse (S^[n] x) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    rw [Function.iterate_succ_apply,Nat.add_comm n 1,add]
    simp only [List.reverse_append,word,Function.iterate_one,Function.iterate_zero_apply,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    exact .cons a (digit_spec a).1 (digit_spec a).2 (ih (oddIter (by omega) a 1))

theorem decode_word (a : x%2=1) (n : ℕ) :
    endpoint (S^[n] x) (word x n) = x ∧ legal (S^[n] x) (word x n) :=
  inverse (path a n)

theorem ratio (a : x%2=1) :
    w x / x = 3 / (2:ℝ)^digit x / S x := by
  have p : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have t : (2:ℝ)^digit x * S x = 3*x+1 := by exact_mod_cast (digit_spec a).2
  rw [show 3 / (2:ℝ)^digit x / S x = 3/((2:ℝ)^digit x * S x) by ring,t]
  unfold w
  field_simp
  ring

theorem exact (a : x%2=1) (n : ℕ) :
    weight x n / x = factor n (word x n).sum / S^[n] x := by
  induction n with
  | zero => simp [weight,word,factor]
  | succ n ih =>
    let z := S^[n] x
    have u := ratio (oddIter (by omega) a n)
    rw [show weight x (n+1) = weight x n * w z by exact prod_range_succ _ _,
      mul_div_right_comm,ih,word,List.sum_cons,Function.iterate_succ_apply']
    unfold factor
    rw [pow_succ,pow_add]
    unfold z
    linear_combination (3^n/(2:ℝ)^(word x n).sum) * u

theorem actual (a : x%2=1) (n : ℕ) :
    weight x n / x = kernel (word x n) (StreamEdge.rho 0) (S^[n] x) / S^[n] x := by
  rw [exact a n,kernel,if_pos (decode_word a n).2,length,PeriodPath.init,mul_one]

#print axioms decode_word
#print axioms actual
end
end RecordEncode

