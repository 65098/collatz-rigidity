import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! An integer gap isolates the two offset products after cancellation
of the common power of two. -/
namespace TreeSidonGap
variable {y A P Q : ℝ} {m n d : ℕ}

theorem strict (p : 0<A) (h : 4*(3:ℝ)^(2*d)*A<y)
    (b : m ≤ 3^(2*d)) (l : m<n)
    (u : P ≤ y^2) (v : (y-A)^2 ≤ Q) :
    (m:ℝ)*P < (n:ℝ)*Q := by
  have w := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=2*d)
  have c : (m:ℝ) ≤ 3^(2*d) := by exact_mod_cast b
  have f : 2*((m:ℝ)+1)*A < y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [c,w]) p.le) h
  have g : 0<y := lt_trans (by positivity) h
  have r : (m:ℝ)+1 ≤ n := by exact_mod_cast l
  calc
    _ ≤ m*y^2 := mul_le_mul_of_nonneg_left u (by positivity)
    _ < ((m:ℝ)+1)*(y-A)^2 := by
      linarith only [mul_lt_mul_of_pos_right f g,
        show 0 ≤ ((m:ℝ)+1)*A^2 by positivity]
    _ ≤ _ := mul_le_mul r v (sq_nonneg _) (by positivity)

theorem cancel (p : 0<A) (h : 4*(3:ℝ)^(2*d)*A<y) (c : 0<m)
    (b : m ≤ 3^(2*d) ∨ n ≤ 3^(2*d))
    (u : (y-A)^2 ≤ P ∧ P ≤ y^2) (v : (y-A)^2 ≤ Q ∧ Q ≤ y^2)
    (e : (m:ℝ)*P = (n:ℝ)*Q) : P = Q := by
  rcases lt_trichotomy m n with l|l|l
  · exact False.elim ((strict p h (by omega) l u.2 v.1).ne e)
  · subst n
    exact mul_left_cancel₀ (by positivity : (m:ℝ)≠0) e
  exact False.elim ((strict p h (by omega) l v.2 u.1).ne e.symm)

theorem factor {s t r k : ℕ} (p : 0<A) (h : 4*(3:ℝ)^(2*d)*A<y)
    (a : r ≤ 2*d) (b : k ≤ 2*d)
    (u : (y-A)^2 ≤ P ∧ P ≤ y^2) (v : (y-A)^2 ≤ Q ∧ Q ≤ y^2)
    (e : (2:ℝ)^s*3^r*P = (2:ℝ)^t*3^k*Q) : P=Q := by
  let j := min s t
  apply cancel (m:=2^(s-j)*3^r) (n:=2^(t-j)*3^k) p h (by positivity) _ u v
  · push_cast
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^j≠0)
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le (show j≤s from min_le_left ..),
      ←mul_assoc ((2:ℝ)^j),←mul_assoc ((2:ℝ)^j),←pow_add,
      Nat.add_sub_of_le (show j≤t from min_le_right ..)]
    exact e
  rcases le_total s t with l|l
  · left
    simp only [j,min_eq_left l,Nat.sub_self,pow_zero,one_mul]
    exact Nat.pow_le_pow_right (by decide) a
  right
  simp only [j,min_eq_right l,Nat.sub_self,pow_zero,one_mul]
  exact Nat.pow_le_pow_right (by decide) b

theorem bounds {s t : ℝ} (p : 0<A) (h : 4*(3:ℝ)^(2*d)*A<y)
    (a : 0≤s ∧ s≤A) (b : 0≤t ∧ t≤A) :
    (y-A)^2 ≤ (y-s)*(y-t) ∧ (y-s)*(y-t) ≤ y^2 := by
  have w := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=2*d)
  have u : A<y := by linarith only [h,p,mul_le_mul_of_nonneg_right w p.le]
  rw [sq,sq]
  constructor <;> apply mul_le_mul <;> linarith

theorem equal {t₁ t₂ t₃ t₄ : ℝ} {e₁ e₂ e₃ e₄ r₁ r₂ r₃ r₄ : ℕ}
    (p : 0<A) (h : 4*(3:ℝ)^(2*d)*A<y)
    (a₁ : 0≤t₁ ∧ t₁≤A) (a₂ : 0≤t₂ ∧ t₂≤A)
    (a₃ : 0≤t₃ ∧ t₃≤A) (a₄ : 0≤t₄ ∧ t₄≤A)
    (l₁ : r₁≤d) (l₂ : r₂≤d) (l₃ : r₃≤d) (l₄ : r₄≤d)
    (eq : ((2:ℝ)^e₁/3^r₁*(y-t₁))*((2:ℝ)^e₂/3^r₂*(y-t₂)) =
      ((2:ℝ)^e₃/3^r₃*(y-t₃))*((2:ℝ)^e₄/3^r₄*(y-t₄))) :
    (y-t₁)*(y-t₂)=(y-t₃)*(y-t₄) := by
  apply factor (s:=e₁+e₂) (t:=e₃+e₄) (r:=r₃+r₄) (k:=r₁+r₂)
    p h (by omega) (by omega) (bounds p h a₁ a₂) (bounds p h a₃ a₄)
  simp only [pow_add]
  field_simp at eq
  linarith only [eq]

#print axioms strict
#print axioms factor
#print axioms equal
end TreeSidonGap
