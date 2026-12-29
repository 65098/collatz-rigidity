import PaperTripleOffset

namespace PaperTriple
variable {A y P Q G a b c : ℝ} {w i j : ℕ}

/-- Separation of cubic products after the common 2 and 3 factors are removed. -/
theorem gap (p : 0<A) (h : 6*(3:ℝ)^(3*w)*A<y)
    (b : i ≤ 3^(3*w)) (l : i < j)
    (u : P ≤ y^3) (v : (y-A)^3 ≤ Q) :
    (i:ℝ)*P < (j:ℝ)*Q := by
  have z := one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=3*w)
  have c : (i:ℝ) ≤ 3^(3*w) := by exact_mod_cast b
  have f : 3*((i:ℝ)+1)*A < y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [c,z]) p.le) h
  have r : (i:ℝ)+1 ≤ j := by exact_mod_cast l
  have g : A<y := by linarith only [p,h,mul_le_mul_of_nonneg_right z p.le]
  have k := p.trans g
  have t : 0 < y-A := by linarith
  calc
    _ ≤ i*y^3 := mul_le_mul_of_nonneg_left u (by positivity)
    _ < ((i:ℝ)+1)*(y-A)^3 := by
      linarith only [mul_lt_mul_of_pos_right f (show 0<y^2 by positivity),
        show 0 ≤ ((i:ℝ)+1)*A^2*(3*y-A) from
          mul_nonneg (by positivity) (by linarith only [p,g])]
    _ ≤ _ := mul_le_mul r v (by positivity) (by positivity)

theorem isolate (p : 0<A) (h : 6*(3:ℝ)^(3*w)*A<y) (c : 0 < i)
    (b : i ≤ 3^(3*w) ∨ j ≤ 3^(3*w))
    (u : (y-A)^3 ≤ P ∧ P ≤ y^3) (v : (y-A)^3 ≤ Q ∧ Q ≤ y^3)
    (e : (i:ℝ)*P = (j:ℝ)*Q) : P = Q := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((gap p h (by omega) l u.2 v.1).ne e)
  · subst j
    exact mul_left_cancel₀ (by positivity : (i:ℝ)≠0) e
  exact False.elim ((gap p h (by omega) l v.2 u.1).ne e.symm)

theorem align {s t r k : ℕ} (p : 0<A) (h : 6*(3:ℝ)^(3*w)*A<y)
    (a : r ≤ 3*w) (b : k ≤ 3*w)
    (u : (y-A)^3 ≤ P ∧ P ≤ y^3) (v : (y-A)^3 ≤ Q ∧ Q ≤ y^3)
    (e : (2:ℝ)^s*3^r*P = (2:ℝ)^t*3^k*Q) : P=Q := by
  let j := min s t
  apply isolate (i:=2^(s-j)*3^r) (j:=2^(t-j)*3^k) p h (by positivity) _ u v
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

theorem cube (h : A<y) (u : Band y A G a) (v : Band y A G b) (w : Band y A G c) :
    (y-A)^3 ≤ (y-a)*(y-b)*(y-c) ∧ (y-a)*(y-b)*(y-c) ≤ y^3 := by
  have x := u.1
  have z := v.1
  have t := w.1
  have l := u.2.1
  have m := v.2.1
  have n := w.2.1
  have q : 0≤y-A := by linarith
  have r : 0≤y-a := by linarith
  have s : 0≤y-b := by linarith
  have k : 0≤y-c := by linarith
  have p : 0≤y := by linarith
  rw [pow_succ,pow_succ y,sq,sq]
  constructor <;> exact mul_le_mul (mul_le_mul (by linarith) (by linarith)
    (by linarith) (by linarith)) (by linarith) (by linarith) (by positivity)

#print axioms align
end PaperTriple
