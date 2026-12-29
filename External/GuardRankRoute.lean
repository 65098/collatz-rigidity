-- Lean 4.30.0-rc2. An explicit linear budget for steering the relative state to zero.
import GuardRankFuel
namespace GuardRankRoute
open GuardRankFuel ActiveWalk
inductive Route : ℕ → S → Prop where
  | done {n} : Route n dead
  | left {n s} : Route n (L s) → Route (n+1) s
  | right {n s} : Route n (R s) → Route (n+1) s

theorem pad {n s} (a : Route n s) {k : ℕ} (b : n≤k) : Route k s := by
  induction a generalizing k with
  | done => exact .done
  | left _ ih => cases k with
    | zero => omega
    | succ k => exact .left (ih (by omega))
  | right _ ih => cases k with
    | zero => omega
    | succ k => exact .right (ih (by omega))

theorem tiny {c : ℤ} (a : c.natAbs≤2) : Route 4 (0,c) := by
  have t : Route 2 (1,2) := .left (.right (by change Route 0 dead;exact .done))
  have p : Route 3 (0,1) := .left t
  have q : Route 3 (0,-1) := .right t
  rcases (show c=0 ∨ c=1 ∨ c= -1 ∨ c=2 ∨ c= -2 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact .done
  · exact pad p (by decide)
  · exact pad q (by decide)
  · exact .left p
  exact .left q

theorem equal (n : ℕ) (c : ℤ) (b : (c.natAbs-1)*3^n ≤ 4^n) : Route (2*n+4) (0,c) := by
  induction n generalizing c with
  | zero => norm_num at b;exact tiny (by omega)
  | succ n ih =>
    have f (x : ℤ) (l : 4*(x.natAbs-1)≤3*(c.natAbs-1)) : Route (2*n+4) (0,x) := by
      apply ih
      have a := Nat.mul_le_mul_right (3^n) l
      rw [pow_succ,pow_succ 4] at b
      rw [mul_assoc,mul_assoc 3] at a
      rw [← mul_assoc,mul_comm _ 3,mul_comm (4^n)] at b
      omega
    rw [show 2*(n+1)+4=2*n+4+1+1 by omega]
    by_cases e : c%2=0
    · apply Route.left
      simp only [L,e,if_true]
      exact pad (f _ (by omega)) (by omega)
    by_cases w : c%4=3
    · apply Route.left;apply Route.right
      simp only [L,R,e,if_false,show (3*c+1)/2%2≠0 by omega, Nat.zero_add, Nat.one_ne_zero,
        Nat.sub_self, pow_zero]
      exact f _ (by omega)
    apply Route.right;apply Route.right
    simp only [R,e,if_false,if_true,show (1-3*c)/2%2≠0 by omega, Nat.one_ne_zero,
      Nat.sub_self, pow_zero]
    exact f _ (by omega)

theorem zero (m : ℕ) (c : ℤ) (l : c.natAbs≤2^m) : Route (6*m+4) (0,c) := by
  rw [show 6*m+4=2*(3*m)+4 by omega]
  apply equal
  apply (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans l)).trans
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

def charge (h : ℕ) (c : ℤ) := h+2*fuel (h-1)+rank h c

theorem down (n h m : ℕ) (c : ℤ) (a : charge h c≤n)
    (t : (3:ℤ)^h≤2^m) (l : c.natAbs≤2^m) : Route (n+6*(m+2*n)+4) (h,c) := by
  induction n generalizing h m c with
  | zero =>
    unfold charge at a
    have z : h=0 := by omega
    subst h;exact pad (zero m c l) (by omega)
  | succ n ih =>
    cases h with
    | zero => exact pad (zero m c l) (by omega)
    | succ h =>
      have c0 : -(2:ℤ)^m≤c ∧ c≤2^m := by
        have : (c.natAbs:ℤ)≤2^m := by exact_mod_cast l
        omega
      have p : 0<(3:ℤ)^h := by positivity
      have b : (3:ℤ)^h≤3^(h+1) := by rw [pow_succ];omega
      have r (i : ℕ) (y : ℤ) (v : i≤h+1) (g : charge i y≤n)
          (e : -(2:ℤ)^m*4≤y ∧ y≤2^m*4) :
          Route (n+6*(m+2*(n+1))+4) (i,y) := by
        have u : (3:ℤ)^i≤2^(m+2) :=
          (pow_le_pow_right₀ (by decide : (1:ℤ)≤3) v).trans
            (t.trans (pow_le_pow_right₀ (by decide) (by omega)))
        have d : (y.natAbs:ℤ)≤2^(m+2) := by rw [pow_add];omega
        exact pad (ih i (m+2) y g u (by exact_mod_cast d)) (by omega)
      rw [show n+1+6*(m+2*(n+1))+4=n+6*(m+2*(n+1))+4+1 by omega]
      unfold charge at a
      by_cases e : c%2=0
      · have u := fall (h:=h+1) (by omega) e
        by_cases z : rank (h+1) (c/2)<rank (h+1) c
        · apply Route.left;simp only [L,e,if_true];apply r <;> (try unfold charge) <;> omega
        apply Route.right;simp only [R,e,if_true];apply r <;> (try unfold charge) <;> omega
      apply Route.right
      simp only [R,e,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      apply r
      · omega
      · unfold charge
        cases h with
        | zero => have := cap 0 ((c-3^(0:ℕ))/2); simp only [Nat.add_sub_cancel,Nat.zero_sub] at *;omega
        | succ j => have := bank j ((c-3^(j+1))/2); simp only [Nat.add_sub_cancel] at *;omega
      omega
#print axioms zero
#print axioms down
end GuardRankRoute
