import UnitWord

/-! Dyadic offsets below the quadratic separation threshold and uniqueness
of the odd 3-adic unit in a rational 2,3-scaling. -/
namespace TreeSidonOffset
variable {y A t₁ t₂ t₃ t₄ : ℝ} {h : ℕ}

def Grid (h : ℕ) (A t : ℝ) : Prop := 0≤t ∧ t≤A ∧ ∃ k : ℕ, (2:ℝ)^h*t=k

theorem order (p : 0<A) (l : 2^h*A^2 < y)
    (a : Grid h A t₁) (b : Grid h A t₂) (c : Grid h A t₃) (d : Grid h A t₄)
    (e : (y-t₁)*(y-t₂)=(y-t₃)*(y-t₄)) : t₁+t₂ ≤ t₃+t₄ := by
  by_contra! u
  obtain ⟨i,r⟩ := a.2.2
  obtain ⟨j,s⟩ := b.2.2
  obtain ⟨k,t⟩ := c.2.2
  obtain ⟨m,v⟩ := d.2.2
  have z := mul_lt_mul_of_pos_left u (by positivity : 0<(2:ℝ)^h)
  rw [mul_add,mul_add,r,s,t,v] at z
  have w : k+m+1 ≤ i+j := Nat.succ_le_of_lt (by exact_mod_cast z)
  have q : (1:ℝ) ≤ 2^h*(t₁+t₂-(t₃+t₄)) := by
    rw [mul_sub,mul_add,mul_add,r,s,t,v,le_sub_iff_add_le,add_comm]
    exact_mod_cast w
  have f : y*(t₁+t₂-(t₃+t₄)) ≤ A^2 := by
    linarith only [e,mul_nonneg c.1 d.1,mul_le_mul a.2.1 b.2.1 b.1 p.le]
  apply l.not_ge
  calc
    y ≤ y * (2^h*(t₁+t₂-(t₃+t₄))) :=
      le_mul_of_one_le_right ((show 0<(2:ℝ)^h*A^2 by positivity).trans l).le q
    _ = 2^h*(y*(t₁+t₂-(t₃+t₄))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f (by positivity)

theorem pair (p : 0<A) (l : 2^h*A^2 < y)
    (a : Grid h A t₁) (b : Grid h A t₂) (c : Grid h A t₃) (d : Grid h A t₄)
    (e : (y-t₁)*(y-t₂)=(y-t₃)*(y-t₄)) :
    (t₁=t₃ ∧ t₂=t₄) ∨ (t₁=t₄ ∧ t₂=t₃) := by
  have s := le_antisymm (order p l a b c d e) (order p l c d a b e.symm)
  have m : t₁*t₂=t₃*t₄ := by linarith only [e,congrArg (fun x => y*x) s]
  have f : (t₁-t₃)*(t₁-t₄)=0 := by linarith only [m,congrArg (fun x => t₁*x) s]
  rcases mul_eq_zero.mp f with h|h
  · left; constructor <;> linarith
  right; constructor <;> linarith

theorem exponent_le {p e f x z : ℕ} (u : 0<p) (a : ¬p∣x)
    (h : p^e*x=p^f*z) : f ≤ e := by
  by_contra! l
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt l)
  rw [w,Nat.succ_eq_add_one,add_assoc,pow_add,mul_assoc] at h
  have d := Nat.eq_of_mul_eq_mul_left (pow_pos u e) h
  apply a
  rw [d,pow_add,pow_one,mul_assoc]
  exact Nat.dvd_mul_right _ _

theorem unique {x x' r r' e e' : ℕ} (a : x%2=1) (b : x%3≠0)
    (c : x'%2=1) (d : x'%3≠0)
    (h : (3:ℝ)^r*x/2^e=3^r'*x'/2^e') : x=x' := by
  have v : (3:ℕ)^r*x*2^e'=3^r'*x'*2^e :=
    by exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  rw [mul_comm _ (2^e'),mul_comm _ (2^e)] at v
  have u : ¬2∣3^r*x := by
    intro t
    rcases Nat.prime_two.dvd_mul.mp t with p|p
    · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow p)
    omega
  have w : ¬2∣3^r'*x' := by
    intro t
    rcases Nat.prime_two.dvd_mul.mp t with p|p
    · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow p)
    omega
  have eq := le_antisymm (exponent_le (by decide) u v) (exponent_le (by decide) w v.symm)
  subst e'
  have q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) v
  have er := le_antisymm (exponent_le (by decide) (show ¬3∣x by omega) q)
    (exponent_le (by decide) (show ¬3∣x' by omega) q.symm)
  subst r'
  exact Nat.eq_of_mul_eq_mul_left (by positivity) q

#print axioms pair
#print axioms unique
end TreeSidonOffset
