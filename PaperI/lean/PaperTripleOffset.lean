import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Separating the first two coefficient gaps via the translated grid.
The grid condition is imposed on y-t, not on t. -/
namespace PaperTriple

def Match {α : Type*} (a b c d e f : α) : Prop :=
  (a=d ∧ ((b=e ∧ c=f) ∨ (b=f ∧ c=e))) ∨
  (a=e ∧ ((b=d ∧ c=f) ∨ (b=f ∧ c=d))) ∨
  (a=f ∧ ((b=d ∧ c=e) ∨ (b=e ∧ c=d)))

def Band (y A G t : ℝ) : Prop := 0 ≤ t ∧ t ≤ A ∧ ∃ n : ℕ, G*(y-t)=n

def linear (a b c : ℝ) := a+b+c
def quad (a b c : ℝ) := a*b+a*c+b*c

variable {y A G a b c d e f : ℝ}

theorem sep {u v : ℝ} (hu : ∃ n : ℕ, u=n) (hv : ∃ n : ℕ, v=n)
    (l : v<u) : 1 ≤ u-v := by
  obtain ⟨i,rfl⟩ := hu
  obtain ⟨j,rfl⟩ := hv
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast Nat.succ_le_of_lt (show j < i by exact_mod_cast l)

theorem grid₁ (u : Band y A G a) (v : Band y A G b) (w : Band y A G c) :
    ∃ n : ℕ, G*(3*y-linear a b c)=n := by
  obtain ⟨i,p⟩ := u.2.2
  obtain ⟨j,q⟩ := v.2.2
  obtain ⟨k,r⟩ := w.2.2
  exact ⟨i+j+k, by push_cast; unfold linear; linarith only [p,q,r]⟩

theorem grid₂ (u : Band y A G a) (v : Band y A G b) (w : Band y A G c) :
    ∃ n : ℕ, G^2*(3*y^2-2*y*linear a b c+quad a b c)=n := by
  obtain ⟨i,p⟩ := u.2.2
  obtain ⟨j,q⟩ := v.2.2
  obtain ⟨k,r⟩ := w.2.2
  refine ⟨i*j+i*k+j*k,?_⟩
  push_cast
  rw [←p,←q,←r]
  unfold linear quad
  ring

theorem bounds (u : Band y A G a) (v : Band y A G b) (w : Band y A G c) :
    (0 ≤ quad a b c ∧ quad a b c ≤ 3*A^2) ∧ (0 ≤ a*b*c ∧ a*b*c ≤ A^3) := by
  have p := u.1.trans u.2.1
  have r := mul_le_mul u.2.1 v.2.1 v.1 p
  have s := mul_le_mul u.2.1 w.2.1 w.1 p
  have t := mul_le_mul v.2.1 w.2.1 w.1 p
  obtain ⟨ua,_,_⟩ := u
  obtain ⟨vb,_,_⟩ := v
  have wc := w.1
  unfold quad
  exact ⟨⟨by positivity,by linarith only [r,s,t]⟩,
    by positivity,by linarith only [mul_le_mul r w.2.1 wc (by positivity)]⟩

theorem first_le (p : 0<A) (g : 0<G) (h : A<y) (l : 4*A^2*G<y)
    (u : Band y A G a) (v : Band y A G b) (w : Band y A G c)
    (x : Band y A G d) (z : Band y A G e) (t : Band y A G f)
    (eq : (y-a)*(y-b)*(y-c)=(y-d)*(y-e)*(y-f)) :
    linear a b c ≤ linear d e f := by
  by_contra! r
  have j := sep (grid₁ x z t) (grid₁ u v w)
    (mul_lt_mul_of_pos_left (by linarith only [r]) g)
  have yp := p.trans h
  obtain ⟨⟨_,s⟩,q,_⟩ := bounds u v w
  obtain ⟨⟨b₀,_⟩,_,b₁⟩ := bounds x z t
  have m : y^2*(linear a b c-linear d e f) ≤ 4*A^2*y := by
    unfold linear
    unfold quad at s b₀
    linarith only [eq,q,b₁,mul_le_mul_of_nonneg_right s yp.le,
      mul_nonneg b₀ yp.le,mul_le_mul_of_nonneg_left h.le (sq_nonneg A)]
  linarith only [mul_le_mul_of_nonneg_left m g.le,
    mul_le_mul_of_nonneg_left j (sq_nonneg y),mul_lt_mul_of_pos_right l yp]

theorem second_le (p : 0<A) (g : 0<G) (h : A<y) (l : A^3*G^2<y)
    (u : Band y A G a) (v : Band y A G b) (w : Band y A G c)
    (x : Band y A G d) (z : Band y A G e) (t : Band y A G f)
    (eq : (y-a)*(y-b)*(y-c)=(y-d)*(y-e)*(y-f))
    (s : linear a b c=linear d e f) : quad a b c ≤ quad d e f := by
  by_contra! r
  have j := sep (grid₂ u v w) (grid₂ x z t)
    (mul_lt_mul_of_pos_left (by rw [s]; linarith only [r]) (by positivity))
  rw [s] at j
  have m : y*(quad a b c-quad d e f) ≤ A^3 := by
    have k := congrArg (fun n => y^2*n) s
    unfold linear at k
    unfold quad
    linarith only [eq,k,(bounds u v w).2.2,(bounds x z t).2.1]
  linarith only [l,mul_le_mul_of_nonneg_left m (sq_nonneg G),
    mul_le_mul_of_nonneg_left j (p.trans h).le]

theorem rest (s : b+c=e+f) (q : b*c=e*f) :
    (b=e ∧ c=f) ∨ (b=f ∧ c=e) := by
  have z : (b-e)*(b-f)=0 := by linarith only [q,congrArg (fun n => b*n) s]
  rcases mul_eq_zero.mp z with u|u
  · left; constructor <;> linarith only [u,s]
  right; constructor <;> linarith only [u,s]

theorem offset (p : 0<A) (g : 0<G) (h : A<y) (l : 4*A^2*G<y) (m : A^3*G^2<y)
    (u : Band y A G a) (v : Band y A G b) (w : Band y A G c)
    (x : Band y A G d) (z : Band y A G e) (t : Band y A G f)
    (eq : (y-a)*(y-b)*(y-c)=(y-d)*(y-e)*(y-f)) :
    Match a b c d e f := by
  have s := le_antisymm (first_le p g h l u v w x z t eq)
    (first_le p g h l x z t u v w eq.symm)
  have q := le_antisymm (second_le p g h m u v w x z t eq s)
    (second_le p g h m x z t u v w eq.symm s.symm)
  unfold linear at s
  unfold quad at q
  have r : a*b*c=d*e*f := by
    linarith only [eq,congrArg (fun n => y^2*n) s,congrArg (fun n => y*n) q]
  have j : (a-d)*(a-e)*(a-f)=0 := by
    linarith only [r,congrArg (fun n => a^2*n) s,congrArg (fun n => a*n) q]
  simp only [mul_eq_zero,sub_eq_zero] at j
  rcases j with (rfl|rfl)|rfl
  · exact Or.inl ⟨rfl,rest (by linarith only [s])
      (by linarith only [q,congrArg (fun n => a*n) s])⟩
  · exact Or.inr (Or.inl ⟨rfl,rest (by linarith only [s])
      (by linarith only [q,congrArg (fun n => a*n) s])⟩)
  exact Or.inr (Or.inr ⟨rfl,rest (by linarith only [s])
    (by linarith only [q,congrArg (fun n => a*n) s])⟩)

#print axioms offset
end PaperTriple
