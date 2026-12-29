import TreeSidonHeight

/-! The offset sum has mesh 3^m / 2^h when the four depths are at least m.
The product bound only uses their common pair depth, not twice the maximum. -/
namespace PaperTernary
variable {x y d h r e m b : ℕ} {t : ℝ}

/-- The shifted offset is on an integer lattice even at depth zero. -/
def Mesh (h m y : ℕ) (t : ℝ) := ∃ i : ℕ, (2:ℝ)^h*(y-t) = 3^m*i

theorem mesh (a : e ≤ h) (l : m ≤ r)
    (f : (x:ℝ) = 2^e/3^r*((y:ℝ)-t)) : Mesh h m y t := by
  refine ⟨2^(h-e)*3^(r-m)*x,?_⟩
  push_cast
  have f₂ : (2:ℝ)^h = 2^(h-e)*2^e := by rw [←pow_add,Nat.sub_add_cancel a]
  rw [f,f₂]
  have q : (3:ℝ)^m*3^(r-m)=3^r := by rw [←pow_add,Nat.add_sub_of_le l]
  field_simp
  linear_combination (t-(y:ℝ)) * q

theorem align {i j u v : ℕ} (eq : (3:ℝ)^i*2^u = 3^j*2^v) : i=j ∧ u=v := by
  have a : (3:ℕ)^i*2^u=3^j*2^v := by exact_mod_cast eq
  have unit (k : ℕ) : ¬3∣2^k := fun p =>
    (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow p)
  have t := le_antisymm (TreeSidonOffset.exponent_le (by decide) (unit v) a.symm)
    (TreeSidonOffset.exponent_le (by decide) (unit u) a)
  subst j
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_left (by positivity) a)⟩

variable {s t u v : ℝ}

theorem sumGap (a : Mesh h m y s) (c : Mesh h m y t)
    (f : Mesh h m y u) (g : Mesh h m y v) (l : u+v<s+t) :
    (3:ℝ)^m ≤ 2^h*(s+t-(u+v)) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := c
  obtain ⟨k,hk⟩ := f
  obtain ⟨n,hn⟩ := g
  have eq : (2:ℝ)^h*(s+t-(u+v)) = 3^m*((k:ℝ)+n-(i+j)) := by
    linear_combination hk+hn-hi-hj
  have pos : 0 < (k:ℝ)+n-(i+j) := by
    have z := mul_pos (by positivity : 0<(2:ℝ)^h) (sub_pos.mpr l)
    rw [eq] at z
    exact pos_of_mul_pos_right z (by positivity)
  have z : i+j+1 ≤ k+n := Nat.succ_le_of_lt (by exact_mod_cast sub_pos.mp pos)
  rw [eq]
  apply le_mul_of_one_le_right (by positivity)
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast z

theorem separation (l : (2:ℝ)^h*(3/2)^d < 2^b*y) (p : b ≤ m) :
    (2:ℝ)^h*(3/2)^(d+m) < 3^m*y := by
  have k := l.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) p) (Nat.cast_nonneg _))
  have z := mul_lt_mul_of_pos_right k (by positivity : 0<(3/2:ℝ)^m)
  rw [mul_right_comm _ (y:ℝ),←mul_pow,show (2:ℝ)*(3/2)=3 by norm_num] at z
  rwa [pow_add,←mul_assoc]

theorem order (a : Mesh h m y s) (c : Mesh h m y t)
    (f : Mesh h m y u) (g : Mesh h m y v)
    (z : 0 ≤ u*v) (w : s*t ≤ (3/2:ℝ)^(d+m))
    (l : (2:ℝ)^h*(3/2)^d < 2^b*y) (p : b ≤ m)
    (q : (y-s)*(y-t) = (y-u)*(y-v)) : s+t ≤ u+v := by
  by_contra! r
  have k := sumGap a c f g r
  have j : (y:ℝ)*(s+t-(u+v)) ≤ (3/2)^(d+m) := by linarith only [q,w,z]
  apply (separation l p).not_ge
  calc
    _ ≤ (2:ℝ)^h*(s+t-(u+v))*y := mul_le_mul_of_nonneg_right k (by positivity)
    _ = (2:ℝ)^h*(y*(s+t-(u+v))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left j (by positivity)

theorem pair (a : Mesh h m y s) (c : Mesh h m y t)
    (f : Mesh h m y u) (g : Mesh h m y v)
    (z : 0 ≤ u*v ∧ u*v ≤ (3/2:ℝ)^(d+m))
    (w : 0 ≤ s*t ∧ s*t ≤ (3/2:ℝ)^(d+m))
    (l : (2:ℝ)^h*(3/2)^d < 2^b*y) (p : b ≤ m)
    (q : (y-s)*(y-t) = (y-u)*(y-v)) :
    (s=u ∧ t=v) ∨ (s=v ∧ t=u) := by
  have e := le_antisymm (order a c f g z.1 w.2 l p q) (order f g a c w.1 z.2 l p q.symm)
  have j : s*t=u*v := by linarith only [q,congrArg (fun r => (y:ℝ)*r) e]
  have k : (s-u)*(s-v)=0 := by linarith only [j,congrArg (fun r => s*r) e]
  rcases mul_eq_zero.mp k with i|i
  · left; constructor <;> linarith
  right; constructor <;> linarith

#print axioms mesh
#print axioms align
#print axioms pair
end PaperTernary
