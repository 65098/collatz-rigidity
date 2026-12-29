-- Lean 4.19 / 4.30-rc2. Only RiseClock.
import RiseClock
namespace SummitSix
open CrossScale Clock24

def rem3 (M : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | h+1,n => let a := rem3 M h (n/2); (a*a*3^(n%2))%M

theorem eval3 {M : Nat} (p : 1<M) (h n : Nat) (l : n<2^h) :
    3^n%M=rem3 M h n := by
  induction h generalizing n with
  | zero =>
    rw [show n=0 by simp at l;omega, Nat.pow_zero,Nat.mod_eq_of_lt p]; rfl
  | succ h ih =>
    rw [Nat.pow_succ] at l
    have e : 3^n=3^(n/2)*3^(n/2)*3^(n%2) := by
      rw [← Nat.pow_add,← Nat.pow_add,show n/2+n/2+n%2=n by omega]
    rw [e,rem3,← ih (n/2) (by omega)]
    rw [Nat.mul_mod, Nat.mul_mod (_ % M * (_ % M)), Nat.mul_mod (3^(n/2)) (3^(n/2))]

def idx (k : Nat) := 1633157911+4294967296*k
theorem residue (k : Nat) : 3^(idx k)%2^34=11038710859 := by
  unfold idx
  induction k with
  | zero =>
    refine (eval3 (by decide : 1<2^34) 33 (1633157911+4294967296*0) (by decide)).trans ?_
    decide +kernel
  | succ k ih =>
    have f : 3^4294967296%2^34=1 := by
      rw [eval3 (by decide) 33 _ (by decide)]
      decide +kernel
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,f]

set_option maxRecDepth 8192 in
theorem rows (i : Nat) (l : i<6) : RiseClock.Row (2*i) 34 11038710859 := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sync (k i : Nat) (l : i<6) :
    run (3^(idx k+2*i)-1) 34=run (3^(idx k)-1) 34 := by
  rw [Nat.pow_add,Nat.mul_comm (3^(idx k))]
  exact RiseClock.extend (rows i l) (residue k)
#print axioms sync
end SummitSix
