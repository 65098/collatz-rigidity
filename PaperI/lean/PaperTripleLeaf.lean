import PaperTripleAlign
import TreeSidonOffset

namespace PaperTriple

def B3 (P : ℕ → Prop) := ∀ {a b c d e f}, P a → P b → P c → P d → P e → P f →
  a*b*c=d*e*f → Match a b c d e f

/-- One choice of path, recording its depth as m+r. -/
structure Leaf (y m w : ℕ) (A G : ℝ) (x : ℕ) where
  o : x%2=1
  u : x%3≠0
  t : ℝ
  r : ℕ
  e : ℕ
  l : r≤w
  b : Band y A G t
  form : (3:ℝ)^m*3^r*x=2^e*((y:ℝ)-t)

variable {A G : ℝ} {y m w x₁ x₂ x₃ x₄ x₅ x₆ : ℕ}

theorem same (a : Leaf y m w A G x₁) (b : Leaf y m w A G x₂)
    (t : a.t=b.t) : x₁=x₂ := by
  apply TreeSidonOffset.unique (r:=m+a.r) (r':=m+b.r)
    (e:=a.e) (e':=b.e) a.o a.u b.o b.u
  rw [pow_add,pow_add,a.form,b.form,t,mul_comm ((2:ℝ)^a.e),mul_comm ((2:ℝ)^b.e),
    mul_div_cancel_right₀ _ (by positivity),mul_div_cancel_right₀ _ (by positivity)]

theorem product (a : Leaf y m w A G x₁) (b : Leaf y m w A G x₂)
    (c : Leaf y m w A G x₃) :
    (3:ℝ)^(a.r+b.r+c.r)*((3^m)^3*(x₁:ℝ)*x₂*x₃) =
      2^(a.e+b.e+c.e)*(((y:ℝ)-a.t)*(y-b.t)*(y-c.t)) := by
  simp only [pow_add]
  have e := congrArg₂ (· * ·) (congrArg₂ (· * ·) a.form b.form) c.form
  linarith only [e]

theorem leaves (p : 0<A) (h : 6*(3:ℝ)^(3*w)*A<y)
    (g : 0<G) (l : 4*A^2*G<y) (s : A^3*G^2<y)
    (a : Leaf y m w A G x₁) (b : Leaf y m w A G x₂) (c : Leaf y m w A G x₃)
    (d : Leaf y m w A G x₄) (e : Leaf y m w A G x₅) (f : Leaf y m w A G x₆)
    (eq : x₁*x₂*x₃=x₄*x₅*x₆) :
    Match x₁ x₂ x₃ x₄ x₅ x₆ := by
  have z := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=3*w)
  have k : A<y := by linarith only [p,h,mul_le_mul_of_nonneg_right z p.le]
  have al := align (s:=a.e+b.e+c.e) (t:=d.e+e.e+f.e) (r:=d.r+e.r+f.r) (k:=a.r+b.r+c.r)
    p h (by have := d.l; have := e.l; have := f.l; omega)
    (by have := a.l; have := b.l; have := c.l; omega)
    (cube k a.b b.b c.b) (cube k d.b e.b f.b)
  have q : (x₁:ℝ)*x₂*x₃=(x₄:ℝ)*x₅*x₆ := by exact_mod_cast eq
  have r := offset p g k l s a.b b.b c.b d.b e.b f.b (al (by
    rw [mul_comm ((2:ℝ)^_),mul_assoc,←product a b c,
      mul_comm ((2:ℝ)^_),mul_assoc ((3:ℝ)^_) ((2:ℝ)^_),←product d e f]
    simp only [mul_assoc] at q ⊢
    rw [q]
    ring))
  rcases r with ⟨i,⟨j,k'⟩|⟨j,k'⟩⟩|⟨i,⟨j,k'⟩|⟨j,k'⟩⟩|⟨i,⟨j,k'⟩|⟨j,k'⟩⟩
  · exact Or.inl ⟨same a d i,Or.inl ⟨same b e j,same c f k'⟩⟩
  · exact Or.inl ⟨same a d i,Or.inr ⟨same b f j,same c e k'⟩⟩
  · exact Or.inr (Or.inl ⟨same a e i,Or.inl ⟨same b d j,same c f k'⟩⟩)
  · exact Or.inr (Or.inl ⟨same a e i,Or.inr ⟨same b f j,same c d k'⟩⟩)
  · exact Or.inr (Or.inr ⟨same a f i,Or.inl ⟨same b d j,same c e k'⟩⟩)
  exact Or.inr (Or.inr ⟨same a f i,Or.inr ⟨same b e j,same c d k'⟩⟩)

#print axioms leaves
end PaperTriple
