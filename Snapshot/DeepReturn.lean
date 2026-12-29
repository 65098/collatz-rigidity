import NineDescent

namespace DeepReturn
open NineDescent
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
include even odd

theorem transfer (k b i d t : Nat)
    (p : run k (1*2^k,1*b) = (3^i,1))
    (q : run k (3*2^k,3*b) = (3^(i+1),2))
    (r : run (2*(i+d)) (1*2^(2*(i+d)),1*1) = (3^(i+d),1))
    (s : run (2*(i+d)) (3*2^(2*(i+d)),3*1) = (3^(i+d+1),2)) :
    pair f (2^k*(3^d*t)+b) = pair f (2^(2*(i+d))*t+1) := by
  have a := arm f even odd k b 1 _ _ (3^d*t) p
  have c := arm f even odd k b 3 _ _ (3^d*t) q
  have e := arm f even odd _ 1 1 _ _ t r
  have g := arm f even odd _ 1 3 _ _ t s
  rw [← Nat.mul_assoc (3^i),← Nat.pow_add] at a
  rw [← Nat.mul_assoc (3^(i+1)),← Nat.pow_add,show i+1+d=i+d+1 by omega] at c
  exact Prod.ext (by simpa only [Nat.one_mul, pair] using a.trans e.symm) (c.trans g.symm)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem return4 (t : Nat) :
    pair f (2^48*(3^4*t)+146449) = pair f (2^46*t+1) :=
  transfer f even odd 48 146449 19 4 t (by decide) (by decide) (by decide) (by decide)

theorem return5 (t : Nat) :
    pair f (2^59*(3^3*t)+139105) = pair f (2^58*t+1) :=
  transfer f even odd 59 139105 26 3 t (by decide) (by decide) (by decide) (by decide)

theorem block4 (t : Nat) :
    pair f (2^48*(3^4*t)+146449) = pair f (16*(3^21*t)+1) := by
  rw [return4 f even odd]
  rw [show 2^46*t+1=16*(4^21*t)+1 by omega]
  exact iterateFold f even odd 21 t

theorem block5 (t : Nat) :
    pair f (2^59*(3^3*t)+139105) = pair f (16*(3^27*t)+1) := by
  rw [return5 f even odd]
  rw [show 2^58*t+1=16*(4^27*t)+1 by omega]
  exact iterateFold f even odd 27 t

omit even odd in
theorem decrease4 (t : Nat) (h : t>0) :
    16*(3^21*t)+1 < 2^46*t+1 ∧ 2^46*t+1 < 2^48*(3^4*t)+146449 := by omega
omit even odd in
theorem decrease5 (t : Nat) (h : t>0) :
    16*(3^27*t)+1 < 2^58*t+1 ∧ 2^58*t+1 < 2^59*(3^3*t)+139105 := by omega
#print axioms return4
#print axioms return5
#print axioms block4
#print axioms block5
#print axioms decrease4
#print axioms decrease5
end DeepReturn

namespace DeepReturn
open NineDescent
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
include even odd
theorem extend4 (s v : Nat) :
    pair f (2^48*(3^4*(4^s*v))+146449) =
      pair f (16*(3^(21+s)*v)+1) := by
  rw [block4 f even odd, Nat.pow_add, Nat.mul_assoc (3^21),
      Nat.mul_left_comm (3^21) (4^s), Nat.mul_left_comm (3^21) (3^s)]
  exact iterateFold f even odd s _
theorem extend5 (s v : Nat) :
    pair f (2^59*(3^3*(4^s*v))+139105) =
      pair f (16*(3^(27+s)*v)+1) := by
  rw [block5 f even odd, Nat.pow_add, Nat.mul_assoc (3^27),
      Nat.mul_left_comm (3^27) (4^s), Nat.mul_left_comm (3^27) (3^s)]
  exact iterateFold f even odd s _

theorem short4 (t : Nat) :
    pair f (2048*t+913) = pair f (64*(9*t+4)+1) := by
  have a := arm f even odd 11 913 1 243 109 t (by decide)
  have b := arm f even odd 11 913 3 729 326 t (by decide)
  have c := arm f even odd 6 1 1 27 1 (9*t+4) (by decide)
  have d := arm f even odd 6 1 3 81 2 (9*t+4) (by decide)
  rw [show 27*(9*t+4)+1=243*t+109 by omega] at c
  rw [show 81*(9*t+4)+2=729*t+326 by omega] at d
  simp only [Nat.one_mul] at a c
  exact Prod.ext (a.trans c.symm) (b.trans d.symm)

theorem short5 (t : Nat) :
    pair f (524288*t+116641) = pair f (1024*(9*t+2)+1) := by
  have a := arm f even odd 19 116641 1 2187 487 t (by decide)
  have b := arm f even odd 19 116641 3 6561 1460 t (by decide)
  have c := arm f even odd 10 1 1 243 1 (9*t+2) (by decide)
  have d := arm f even odd 10 1 3 729 2 (9*t+2) (by decide)
  rw [show 243*(9*t+2)+1=2187*t+487 by omega] at c
  rw [show 729*(9*t+2)+2=6561*t+1460 by omega] at d
  simp only [Nat.one_mul] at a c
  exact Prod.ext (a.trans c.symm) (b.trans d.symm)
#print axioms extend4
#print axioms extend5
#print axioms short4
#print axioms short5
end DeepReturn

namespace DeepReturn
open NineDescent
theorem last17 {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2)) (t : Nat) :
    pair f (64*t+17) = (f (27*t+8), f (81*t+22)) := by
  have a := arm f even odd 6 17 1 27 8 t (by decide)
  have b := arm f even odd 6 17 3 81 22 t (by decide)
  simp only [Nat.one_mul] at a
  exact Prod.ext a b
#print axioms last17
end DeepReturn
