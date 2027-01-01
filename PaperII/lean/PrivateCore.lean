import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

namespace Q2Audit
variable {α : Type*} {x q v : α → ℕ}

def Isolated (x q : α → ℕ) : Prop :=
  ∀ a, ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 3 ∧ p ∣ x a ∧ ∀ b, p ∣ x b → q b = q a

theorem liftPrime (fac : ∀ a, x a = q a * 3 ^ v a)
    (hp : Isolated x q) : ∀ a, ∃ p : ℕ, p.Prime ∧ p ∣ q a ∧ ∀ b, p ∣ q b → q b = q a := by
  intro a
  obtain ⟨p,prime,nt,dvd,uniq⟩ := hp a
  rw [fac a,prime.dvd_mul] at dvd
  refine ⟨p,prime,dvd.resolve_right (fun h => nt (prime.dvd_of_dvd_pow h)),?_⟩
  intro b db
  apply uniq
  rw [fac b]
  exact dvd_mul_of_dvd_left db _

theorem split (fac : ∀ a, x a = q a * 3 ^ v a) (s : Multiset α) :
    (s.map x).prod = (s.map q).prod * 3 ^ (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,fac a,ih,pow_add]
    ac_rfl

theorem nonzero (pos : ∀ a, q a ≠ 0) (s : Multiset α) : (s.map q).prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul_ne_zero (pos a) ih

theorem unitProd (unit : ∀ a, ¬ 3 ∣ q a) (s : Multiset α) : ¬ 3 ∣ (s.map q).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Nat.prime_three.dvd_mul]
    exact not_or_intro (unit a) ih

theorem readCount (pos : ∀ a, q a ≠ 0) (n p : ℕ)
    (uniq : ∀ a, p ∣ q a → q a = n) (s : Multiset α) :
    (s.map q).prod.factorization p = (s.map q).count n * n.factorization p := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Nat.factorization_mul (pos a) (nonzero pos s),
        Finsupp.add_apply,ih,Multiset.count_cons,add_mul]
    by_cases h : n = q a
    · rw [if_pos h,h,one_mul,add_comm]
    · rw [if_neg h,zero_mul,add_zero,Nat.factorization_eq_zero_of_not_dvd
        (fun hd => h (uniq a hd).symm),zero_add]

theorem allOrders (fac : ∀ a, x a = q a * 3 ^ v a)
    (unit : ∀ a, ¬ 3 ∣ q a) (hp : Isolated x q) (s t : Multiset α) :
    (s.map x).prod = (t.map x).prod ↔
      s.map q = t.map q ∧ (s.map v).sum = (t.map v).sum := by
  have pos : ∀ a, q a ≠ 0 := fun a h => unit a (h.symm ▸ dvd_zero _)
  rw [split fac,split fac]
  constructor
  · intro he
    have val (u : Multiset α) :
        ((u.map q).prod * 3 ^ (u.map v).sum).factorization 3 = (u.map v).sum := by
      rw [Nat.factorization_mul (nonzero pos u) (pow_ne_zero _ (by decide)),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (unitProd unit u),Nat.factorization_pow]
      simp [Nat.prime_three.factorization]
    have hv := (val s).symm.trans ((congrArg (fun z : ℕ => z.factorization 3) he).trans (val t))
    rw [hv] at he
    have hq := Nat.mul_right_cancel (Nat.pow_pos (by decide)) he
    refine ⟨Multiset.ext.mpr ?_,hv⟩
    intro n
    by_cases ha : ∃ a, q a = n
    · obtain ⟨a,rfl⟩ := ha
      obtain ⟨p,pr,dp,uniq⟩ := liftPrime fac hp a
      apply Nat.mul_right_cancel (pr.factorization_pos_of_dvd (pos a) dp)
      rw [← readCount pos _ _ uniq,← readCount pos _ _ uniq,hq]
    · have vanish (u : Multiset α) : (u.map q).count n = 0 := by
        rw [Multiset.count_eq_zero,Multiset.mem_map]
        exact fun ⟨a,_,h⟩ => ha ⟨a,h⟩
      rw [vanish,vanish]
  · rintro ⟨h,k⟩
    rw [h,k]

end Q2Audit
#print axioms Q2Audit.allOrders
