import Std
namespace NineDescent
abbrev P := Nat × Nat
def val (p : P) (t : Nat) := p.1*t+p.2
def nextP (p : P) : P :=
  if p.2 % 2 = 0 then (p.1/2, p.2/2) else (3*(p.1/2),3*(p.2/2)+2)
def run : Nat → P → P
  | 0, p => p
  | n+1, p => run n (nextP p)
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
include even odd
theorem one (p : P) (t : Nat) (h : 2 ∣ p.1) :
    f (val p t) = f (val (nextP p) t) := by
  have a : p.1*t = 2*((p.1/2)*t) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' h]
  unfold nextP
  split
  · rw [show val p t = 2*val (p.1/2,p.2/2) t by simp only [val]; omega, even]
  · rw [show val p t = 2*((p.1/2)*t+p.2/2)+1 by unfold val; omega,odd]
    simp only [val, Nat.mul_assoc]; congr 1; omega

theorem many (n : Nat) (p : P) (t : Nat) (h : 2^n ∣ p.1) :
    f (val p t) = f (val (run n p) t) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have h1 := Nat.dvd_trans (Nat.dvd_mul_left 2 (2^n)) h
    have h2 : 2^n ∣ p.1/2 := by
      obtain ⟨r,hr⟩ := h
      exact ⟨r,by rw [hr,Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]⟩
    refine (one f even odd p t h1).trans (ih (nextP p) ?_)
    unfold nextP
    split
    · exact h2
    · exact Nat.dvd_trans h2 (Nat.dvd_mul_left _ 3)

theorem arm (k b j a c t : Nat)
    (check : run k (j*2^k,j*b) = (a,c)) :
    f (j*(2^k*t+b)) = f (a*t+c) := by
  have h := many f even odd k (j*2^k,j*b) t (Nat.dvd_mul_left _ _)
  rw [check] at h
  simp only [val,Nat.mul_assoc] at h
  rw [Nat.mul_add]
  exact h

theorem straight (t q : Nat) (h : q = 65536*t+42953) :
    f q = f (9*q) ∧ f (3*q) = f (27*q) := by
  have a := arm f even odd 16 42953 1 6561 4301 t (by decide)
  have b := arm f even odd 16 42953 3 59049 38702 t (by decide)
  have c := arm f even odd 16 42953 9 6561 4301 t (by decide)
  have d := arm f even odd 16 42953 27 59049 38702 t (by decide)
  subst q
  exact ⟨by simpa using a.trans c.symm,b.trans d.symm⟩

theorem crossed (t q : Nat) (h : q = 65536*t+51177) :
    f q = f (27*q) ∧ f (3*q) = f (9*q) := by
  have a := arm f even odd 16 51177 1 19683 15371 t (by decide)
  have b := arm f even odd 16 51177 3 59049 46115 t (by decide)
  have c := arm f even odd 16 51177 9 59049 46115 t (by decide)
  have d := arm f even odd 16 51177 27 19683 15371 t (by decide)
  subst q
  exact ⟨by simpa using a.trans d.symm,b.trans c.symm⟩

theorem nine (q : Nat) (h : q%65536 = 42953 ∨ q%65536 = 51177) :
    q%8 = 1 ∧ 9*q%8 = 1 ∧ q < 9*q ∧
      (f (9*q) ≠ f (3*(9*q)) ↔ f q ≠ f (3*q)) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [show 3*(9*q)=27*q by omega]
  rcases h with h|h
  · obtain ⟨a,b⟩ := straight f even odd (q/65536) q (by omega)
    rw [← a,← b]
  · obtain ⟨a,b⟩ := crossed f even odd (q/65536) q (by omega)
    rw [← a,← b, ne_comm]

theorem normal (t : Nat) :
    f (8*t+1) = f (9*t+2) ∧ f (3*(8*t+1)) = f (27*t+4) ∧
    f (9*(8*t+1)) = f (81*t+11) ∧ f (27*(8*t+1)) = f (243*t+31) := by
  exact ⟨by simpa using arm f even odd 3 1 1 9 2 t (by decide),
    arm f even odd 3 1 3 27 4 t (by decide), arm f even odd 3 1 9 81 11 t (by decide),
    arm f even odd 3 1 27 243 31 t (by decide)⟩
#print axioms nine
#print axioms normal
end NineDescent

namespace NineDescent
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
include even odd
def pair (g : Nat → α) (q : Nat) := (g q, g (3*q))
theorem fold64 (t : Nat) : pair f (64*t+1) = pair f (48*t+1) := by
  have a := arm f even odd 6 1 3 81 2 t (by decide)
  have b := arm f even odd 4 1 3 27 2 (3*t) (by decide)
  have c := odd (32*t)
  have d := even (48*t+1)
  unfold pair
  congr 1 <;> grind

theorem fold49 (t : Nat) : pair f (256*t+49) = pair f (48*t+9) := by
  have p := arm f even odd 8 49 1 81 17 t (by decide)
  have q := arm f even odd 8 49 3 243 47 t (by decide)
  have r := arm f even odd 4 9 1 27 17 (3*t) (by decide)
  have z := arm f even odd 4 9 3 81 47 (3*t) (by decide)
  unfold pair
  congr 1 <;> grind

theorem fold73 (t : Nat) : pair f (256*t+73) = pair f (144*t+41) := by
  have p := arm f even odd 8 73 1 243 71 t (by decide)
  have q := arm f even odd 8 73 3 729 209 t (by decide)
  have r := arm f even odd 4 41 1 27 71 (9*t) (by decide)
  have z := arm f even odd 4 41 3 81 209 (9*t) (by decide)
  unfold pair
  congr 1 <;> grind

theorem fold89 (t : Nat) : pair f (256*t+89) = pair f (72*t+25) := by
  have p := arm f even odd 8 89 1 81 29 t (by decide)
  have q := arm f even odd 8 89 3 243 85 t (by decide)
  have r := arm f even odd 3 25 1 9 29 (9*t) (by decide)
  have z := arm f even odd 3 25 3 27 85 (9*t) (by decide)
  unfold pair
  congr 1 <;> grind

theorem join33 (t : Nat) : f (256*t+33) = f (3*(256*t+33)) := by
  have p := arm f even odd 8 33 1 81 11 t (by decide)
  have q := arm f even odd 8 33 3 81 11 t (by decide)
  simpa using p.trans q.symm

theorem iterateFold (r t : Nat) :
    pair f (16*(4^r*t)+1) = pair f (16*(3^r*t)+1) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (4^r),Nat.mul_assoc (3^r)]
    rw [Nat.mul_left_comm (4^r) 4, show 16*(4*(4^r*t))+1=64*(4^r*t)+1 by omega,
      fold64 f even odd]
    rw [show 48*(4^r*t)+1=16*(4^r*(3*t))+1 by rw [Nat.mul_left_comm (4^r) 3]; omega]
    exact ih _
#print axioms fold49
#print axioms fold73
#print axioms fold89
#print axioms iterateFold
#print axioms join33
end NineDescent

namespace NineDescent
-- Weights multiplied by 4, outgoing coefficients multiplied again by 32.
def credit (r : Nat) := if r%3 = 0 then 9 else 20
def charge (r : Nat) :=
  (if r%48 = 1 then 24*(if r = 97 then 9 else 20) else 0) +
  (if r%48 = 9 then 6*20 else 0) +
  (if r = 41 then 18*20 else 0) +
  (if r%72 = 25 then 9*20 else 0) + 32
set_option maxRecDepth 3000 in
theorem budget : ∀ r : Fin 144, charge r.val + 32*4 ≤ 32*credit r.val := by decide
theorem overlap (m t : Nat) (h : m = 48*t+1) (r : m%144=97) :
    (64*t+1)%3 = 0 := by omega
#print axioms budget
#print axioms overlap
end NineDescent
