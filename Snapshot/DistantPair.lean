import DeepReturn
namespace DistantPair
open NineDescent
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))

include even odd in
theorem bridge (t : Nat) : f (48*t+1) = f (3*(32*t+1)) := by
  have a := arm f even odd 4 1 1 9 1 (3*t) (by decide)
  have b := arm f even odd 5 1 3 27 1 t (by decide)
  grind

include even odd in
theorem crossed (u : Nat) :
    pair f (48*(1024*u+187)+1) = (f (2187*u+400), f (6561*u+1199)) ∧
    pair f (32*(1024*u+187)+1) = (f (6561*u+1199), f (2187*u+400)) := by
  have a := arm f even odd 14 8977 1 729 400 (3*u) (by decide)
  have b := arm f even odd 14 8977 3 2187 1199 (3*u) (by decide)
  have c := arm f even odd 15 5985 1 6561 1199 u (by decide)
  have d := arm f even odd 15 5985 3 2187 400 u (by decide)
  simp only [Nat.one_mul] at a c
  rw [show 48*(1024*u+187)+1=2^14*(3*u)+8977 by omega,
      show 32*(1024*u+187)+1=2^15*u+5985 by omega]
  rw [show 729*(3*u)+400=2187*u+400 by omega] at a
  rw [show 2187*(3*u)+1199=6561*u+1199 by omega] at b
  exact ⟨Prod.ext a b,Prod.ext c d⟩

include even odd in
theorem reverse (t : Nat) (h : t%1024=187) :
    32*t+1 < 48*t+1 ∧
    (f (48*t+1) ≠ f (3*(48*t+1)) ↔ f (32*t+1) ≠ f (3*(32*t+1))) := by
  have xs := crossed f even odd (t/1024)
  rw [show 1024*(t/1024)+187=t by omega] at xs
  simp only [pair,Prod.mk.injEq] at xs
  exact ⟨by omega, by rw [xs.1.1,xs.1.2,xs.2.1,xs.2.2,ne_comm]⟩

def source4 (t : Nat) := 146449+2^48*3^4*t
def source5 (t : Nat) := 139105+2^59*3^3*t
def end4 (t : Nat) := 1+16*3^21*t
def end5 (t : Nat) := 1+16*3^27*t

theorem matchOld (a b : Nat) : end4 a = end5 b ↔ a = 729*b := by
  unfold end4 end5
  omega

include even odd in
theorem oldShare (b : Nat) :
    pair f (source4 (4096*b)) = pair f (source5 b) := by
  have a := DeepReturn.extend4 f even odd 6 b
  have c := DeepReturn.block5 f even odd b
  unfold source4 source5
  rw [show 146449+2^48*3^4*(4096*b)=2^48*(3^4*(4^6*b))+146449 by omega,
      show 139105+2^59*3^3*b=2^59*(3^3*b)+139105 by omega]
  exact a.trans c.symm

theorem offset (b : Nat) : source4 (4096*b) + 688181 = 6 * source5 b := by
  unfold source4 source5
  omega

theorem obstruction (b : Nat) (x : source4 (4096*b) % 2187 = 1)
    (y : source5 b % 729 = 1) : False := by
  have eq := offset b
  omega

theorem sharp : source4 (4096*28) % 729 = 1 ∧ source5 28 % 729 = 1 := by decide
#print axioms bridge
#print axioms crossed
#print axioms reverse
#print axioms oldShare
#print axioms offset
#print axioms obstruction
#print axioms sharp
end DistantPair

namespace DistantPair
open NineDescent
def q4 (u : Nat) := 48*(1024*u+187)+1
def q5 (u : Nat) := 32*(1024*u+187)+1

theorem remote {α : Type} (f : Nat → α) (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2)) (u : Nat) :
    f (16384*(8*u+1)+7556) = f (16384*(9*u+1)+10547) := by
  have h := crossed f even odd u
  simp only [pair,Prod.mk.injEq] at h
  have a := even (q5 u)
  have b := even (2*(q5 u))
  rw [show 16384*(8*u+1)+7556=2*(2*(q5 u)) by unfold q5;omega,b,a,
      show 16384*(9*u+1)+10547=3*(48*(1024*u+187)+1) by omega]
  exact h.2.1.trans h.1.2.symm
#print axioms remote
end DistantPair
