import PaperTripleLeaf
import TreeSidon

/-! Mixed-depth multiplicative B₃ for ancestors of one common root.
The width w bounds the depth difference inside this one band. -/
namespace PaperTriple
open Q1Retention RecordEncode

def source (y m w X x : ℕ) : Prop :=
  x%2=1 ∧ x%3≠0 ∧ x≤X ∧ ∃ r, m≤r ∧ r≤m+w ∧ S^[r] x=y

variable {y m w X x : ℕ}

theorem leaf (h : 6*(3:ℝ)^(3*w)*(3/2:ℝ)^(m+w)<y)
    (a : source y m w X x) :
    ∃ e : ℕ, (2:ℝ)^e/3^m ≤ 2*X*3^w/(y:ℝ) ∧
      ∀ H ≥ e, Nonempty (Leaf y m w ((3/2:ℝ)^(m+w)) (2^H/3^m) x) := by
  obtain ⟨o,u,k,r,l,s,q⟩ := a
  obtain ⟨b,p,f⟩ := TreeSidon.affine o r
  rw [q] at p
  let e := (word x r).sum
  have eq : (2:ℝ)^e*y = (3:ℝ)^r*x+b := by exact_mod_cast p
  have v := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=3*w)
  have g : 2*(3/2:ℝ)^(m+w) < y := by
    linarith only [h,show 0<(3/2:ℝ)^(m+w) by positivity,
      mul_le_mul_of_nonneg_right v (show 0≤(3/2:ℝ)^(m+w) by positivity)]
  have z : (0:ℝ)<y := lt_trans (by positivity) h
  have cap : (b:ℝ) ≤ (2:ℝ)^e*(3/2:ℝ)^(m+w) :=
    f.trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) s)) (by positivity))
  refine ⟨e,?_,?_⟩
  · have t : (3:ℝ)^r*x ≤ 3^(m+w)*X := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) s) (Nat.cast_le.mpr k) (by positivity) (by positivity)
    rw [pow_add] at t
    rw [div_le_div_iff₀ (by positivity) z]
    linarith only [eq,cap,t,mul_lt_mul_of_pos_left g (by positivity : 0<(2:ℝ)^e)]
  intro H d
  have form : (3:ℝ)^m*3^(r-m)*x=2^e*((y:ℝ)-b/2^e) := by
    rw [←pow_add,Nat.add_sub_of_le l,mul_sub,mul_div_cancel₀ _ (by positivity)]
    linarith only [eq]
  refine ⟨⟨o,u,b/2^e,r-m,e,by omega,⟨by positivity,?_,?_⟩,form⟩⟩
  · rw [div_le_iff₀ (by positivity),mul_comm]
    exact cap
  refine ⟨2^(H-e)*3^(r-m)*x,?_⟩
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  calc
    _ = (2:ℝ)^(H-e)*((2:ℝ)^e*((y:ℝ)-b/2^e)) := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel d]
    _ = _ := by rw [←form]; ring

/-- Sufficient conditions using only the root, depth interval and height cutoff. -/
theorem bound (l : 6*(3:ℝ)^(3*w)*(3/2:ℝ)^(m+w)<y)
    (s : 4*((3/2:ℝ)^(m+w))^2*(2*X*3^w/(y:ℝ))<y)
    (q : ((3/2:ℝ)^(m+w))^3*(2*X*3^w/(y:ℝ))^2<y) :
    B3 (source y m w X) := by
  intro a b c d e f u v z t r p eq
  obtain ⟨i₁,k₁,g₁⟩ := leaf l u
  obtain ⟨i₂,k₂,g₂⟩ := leaf l v
  obtain ⟨i₃,k₃,g₃⟩ := leaf l z
  obtain ⟨i₄,k₄,g₄⟩ := leaf l t
  obtain ⟨i₅,k₅,g₅⟩ := leaf l r
  obtain ⟨i₆,k₆,g₆⟩ := leaf l p
  let P := fun i : ℕ => (2:ℝ)^i/3^m ≤ 2*X*3^w/(y:ℝ)
  have join {i j} (a : P i) (b : P j) : P (max i j) := by
    rcases le_total i j with w|w
    · rwa [max_eq_right w]
    rwa [max_eq_left w]
  let H := max (max (max i₁ i₂) i₃) (max (max i₄ i₅) i₆)
  have cap : (2:ℝ)^H/3^m ≤ 2*X*3^w/(y:ℝ) :=
    join (join (join k₁ k₂) k₃) (join (join k₄ k₅) k₆)
  obtain ⟨a'⟩ := g₁ H (by unfold H; omega)
  obtain ⟨b'⟩ := g₂ H (by unfold H; omega)
  obtain ⟨c'⟩ := g₃ H (by unfold H; omega)
  obtain ⟨d'⟩ := g₄ H (by unfold H; omega)
  obtain ⟨e'⟩ := g₅ H (by unfold H; omega)
  obtain ⟨f'⟩ := g₆ H (by unfold H; omega)
  exact leaves (by positivity) l (by positivity)
    ((mul_le_mul_of_nonneg_left cap (by positivity)).trans_lt s)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (by positivity)).trans_lt q)
    a' b' c' d' e' f' eq

#print axioms leaf
#print axioms bound
end PaperTriple
