import Std

namespace SignedBoundary

def g (f : Nat → Int) (n : Nat) := f (2*n+1)
def e (f : Nat → Int) (n : Nat) := f (6*n+1) - f (6*n+2)
def d (f : Nat → Int) (n : Nat) := f (6*n+4) - f (6*n+5)

variable (f : Nat → Int)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))

section
include even odd

theorem route0 (n : Nat) :
    d f (3*n) = e f n - e f (4*n+1) - e f (8*n+2) := by
  unfold d e
  have first := odd (3*n)
  have last := odd (24*n+6)
  have halve := even (9*n+2)
  have twice := even (6*n+2)
  have four := even (12*n+4)
  have next := even (24*n+7)
  have end1 := even (18*n+5)
  have end2 := even (36*n+10)
  grind

theorem route1 (n : Nat) : d f (3*n+1) = e f (4*n+2) := by
  unfold d e
  have first := odd (12*n+6)
  have halve := even (18*n+10)
  have mid := even (12*n+7)
  have last := odd (6*n+3)
  grind

theorem route2 (n : Nat) :
    d f (3*n+2) = e f (16*n+14) + e f (8*n+7) := by
  unfold d e
  have first := odd (48*n+42)
  have halve := even (18*n+16)
  have twice := even (36*n+32)
  have four := even (72*n+64)
  have mid := even (48*n+43)
  have next := even (24*n+22)
  have lastHalf := even (12*n+11)
  have last := odd (6*n+5)
  grind

theorem left (n : Nat) :
    g f (2*n) - g f n = if n%2=0 then e f (n/2) else d f (n/2) := by
  unfold g e d
  have a := odd (2*n)
  have b := even (3*n+1)
  have c := odd n
  rw [a, show 3*(2*n)+2 = 2*(3*n+1) by omega, b, c]
  split
  · rw [show 6*(n/2)+1 = 3*n+1 by omega, show 6*(n/2)+2 = 3*n+2 by omega]
  · rw [show 6*(n/2)+4 = 3*n+1 by omega, show 6*(n/2)+5 = 3*n+2 by omega]

theorem right (n : Nat) :
    g f (2*n+1) - g f n = -d f n := by
  unfold g d
  have a := odd (2*n+1)
  have b := even (3*n+2)
  have c := odd n
  grind

theorem descend32 (q : Nat) :
    e f (32*q+2) = e f (3*q) - e f (16*q+1) := by
  unfold e
  have a := odd (96*q+6)
  have b := even (144*q+10)
  have c := even (72*q+5)
  have h := odd (36*q+2)
  have i := even (54*q+4)
  have j := even (27*q+2)
  have k := odd (9*q)
  have l := even (48*q+4)
  have m := even (24*q+2)
  have o := even (12*q+1)
  have p := odd (6*q)
  have r := even (96*q+7)
  grind

theorem split4 (q : Nat) :
    e f (4*q) = e f (16*q+1) + e f (32*q+2) := by
  rw [descend32 f even odd q]
  unfold e
  have a := odd (12*q)
  have b := even (18*q+1)
  have c := even (12*q+1)
  have h := odd (6*q)
  grind

end

def cost (n : Nat) := d f n - (if n%2=0 then e f (n/2) else d f (n/2))

def leaves : Nat → Nat → Int
  | 0, a => g f a
  | r+1, a => leaves r (2*a) + leaves r (2*a+1)

def flux : Nat → Nat → Int
  | 0, _ => 0
  | r+1, a => (2:Int)^r * cost f a + flux r (2*a) + flux r (2*a+1)

include even odd in
theorem balance (r a : Nat) :
    flux f r a = (2:Int)^r * g f a - leaves f r a := by
  induction r generalizing a with
  | zero => simp [flux, leaves]
  | succ r ih =>
    have localCost : cost f a = 2*g f a - g f (2*a) - g f (2*a+1) := by
      unfold cost
      have h := left f even odd a
      have j := right f even odd a
      omega
    rw [flux, leaves, ih, ih, localCost, Int.mul_sub, Int.mul_sub,
        Int.pow_succ, ← Int.mul_assoc]
    omega

#print axioms route0
#print axioms route1
#print axioms route2
#print axioms descend32
#print axioms split4
#print axioms balance

end SignedBoundary

