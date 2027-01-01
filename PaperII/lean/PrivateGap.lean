import PrivateCore
namespace Q2Audit

def Close (u w P : ℕ) : Prop := u < w + P ∧ w < u + P

theorem close_eq {u w p P : ℕ} (g : Close u w P) (large : P ≤ p)
    (a : p ∣ u) (b : p ∣ w) : u = w := by
  obtain ⟨h,k⟩ := g
  have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub a b) (by omega)
  have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub b a) (by omega)
  omega

theorem odd_core {a b i l e : ℕ} (oa : ¬ 2 ∣ a) (ua : ¬ 3 ∣ a) (ub : ¬ 3 ∣ b)
    (eq : 3^i * a = 2^e * (3^l * b)) : a = b := by
  cases e with
  | succ e =>
    have h : 2 ∣ 3^i * a := by
      rw [eq,pow_succ]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
    rcases Nat.prime_two.dvd_mul.mp h with h|h
    · exact False.elim ((by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h))
    · exact False.elim (oa h)
  | zero =>
    rw [pow_zero,one_mul] at eq
    have val (k u : ℕ) (hu : ¬ 3 ∣ u) : (3^k*u).factorization 3 = k := by
      rw [Nat.factorization_mul (pow_ne_zero k (by decide : (3:ℕ) ≠ 0)) (fun (h : u = 0) => hu (h.symm ▸ dvd_zero _)),
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hu,Nat.factorization_pow]
      simp [Nat.prime_three.factorization]
    have hi : i = l := (val i a ua).symm.trans
      ((congrArg (fun z : ℕ => z.factorization 3) eq).trans (val l b ub))
    rw [hi] at eq
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) eq

variable {α : Type*} {x q v : α → ℕ} {P : ℕ}

def Gap (x : α → ℕ) (P : ℕ) : Prop :=
  ∀ a b, ∃ i l e : ℕ,
    Close (3^i * x a) (2^e * (3^l * x b)) P ∨
    Close (3^i * x b) (2^e * (3^l * x a)) P

theorem byGap (fac : ∀ a, x a = q a * 3 ^ v a)
    (odd : ∀ a, ¬ 2 ∣ x a) (unit : ∀ a, ¬ 3 ∣ q a) (gap : Gap x P)
    (big : ∀ a, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ P ≤ p ∧ p ∣ x a) : Isolated x q := by
  intro a
  obtain ⟨p,prime,hp,large,da⟩ := big a
  refine ⟨p,prime,fun h => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) h),da,?_⟩
  intro b db
  have align (u w : α) (du : p ∣ x u) (dw : p ∣ x w) (i l e : ℕ)
      (g : Close (3^i * x u) (2^e * (3^l * x w)) P) : q u = q w := by
    have eq := close_eq g large (dvd_mul_of_dvd_right du _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dw _) _)
    rw [fac u,fac w,mul_comm (q u),mul_comm (q w),← mul_assoc (3^i),← mul_assoc (3^l),
        ← pow_add,← pow_add] at eq
    apply odd_core _ (unit u) (unit w) eq
    intro h
    apply odd u
    rw [fac u]
    exact dvd_mul_of_dvd_left h _
  obtain ⟨i,l,e,g|g⟩ := gap a b
  · exact (align a b da db i l e g).symm
  · exact align b a db da i l e g

theorem gapOrders (fac : ∀ a, x a = q a * 3 ^ v a)
    (odd : ∀ a, ¬ 2 ∣ x a) (unit : ∀ a, ¬ 3 ∣ q a) (gap : Gap x P)
    (big : ∀ a, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ P ≤ p ∧ p ∣ x a)
    (s t : Multiset α) :
    (s.map x).prod = (t.map x).prod ↔
    s.map q = t.map q ∧ (s.map v).sum = (t.map v).sum :=
  allOrders fac unit (byGap fac odd unit gap big) s t

theorem unitOrders (unit : ∀ a, ¬ 3 ∣ x a) (inj : Function.Injective x)
    (odd : ∀ a, ¬ 2 ∣ x a) (gap : Gap x P)
    (big : ∀ a, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ P ≤ p ∧ p ∣ x a)
    (s t : Multiset α) :
    (s.map x).prod = (t.map x).prod ↔ s = t := by
  have h := gapOrders (v := fun _ => 0) (x := x) (fun a => by simp) odd unit gap big s t
  exact ⟨fun eq => Multiset.map_injective inj (h.mp eq).1,fun eq => by rw [eq]⟩
end Q2Audit
#print axioms Q2Audit.gapOrders
#print axioms Q2Audit.unitOrders
