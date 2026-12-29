-- Lean 4.19 / 4.30-rc2. GuardSwitch + GuardImpostor.
import GuardSwitch
import GuardImpostor
namespace GuardTreeTest
open GuardSwitch CrossScale Clock24 GateTest

def tree (a z : Nat) : Nat → Bool
  | 0 => decide (a≤z)
  | n+1 =>
    if 3^(n+1)*a<2^(n+1)*(z+1) then true
    else decide (a≤z) && tree a (2*z) n &&
      (if z%9=2 ∨ z%9=8 then tree a ((2*z-1)/3) n else true)

theorem sound {a z n : Nat} (b : tree a z n=true) {y i : Nat} (l : y<a)
    (u : y%3≠0) (d : i≤n) (e : run y i=z) : False := by
  induction n generalizing z i with
  | zero =>
    rw [show i=0 by omega,run] at e
    simp [tree] at b;omega
  | succ n ih =>
    rw [tree] at b
    split at b
    next f =>
      obtain ⟨s,h,_,r,v⟩ := GuardImpostor.cap y i
      rw [e] at v
      have j : 2^i*(z+1)≤3^i*(y+1) := by
        apply Nat.le_trans v
        conv => rhs;rw [← r,Nat.pow_add,Nat.mul_assoc]
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_left (by decide) _)
      have w := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (n+1-i))
        (Nat.le_trans j (Nat.mul_le_mul_left (3^i) l))
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel d] at w
      omega
    next =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at b
      cases i with
      | zero => rw [run] at e;omega
      | succ i =>
        have p := unit y i u
        rw [run,T] at e
        split at e
        · exact ih b.1.2 (by omega : i≤n) (by omega)
        · have h : z%9=2 ∨ z%9=8 := by omega
          exact ih (z:=(2*z-1)/3) (by simpa [h] using b.2) (by omega : i≤n) (by omega)

def scan (a n : Nat) : Nat → Bool
  | 0 => tree a a n
  | t+1 => scan a n t && tree a (run a (t+1)) n

theorem verify (a n : Nat) (h : scan a n n=true) : Check a n := by
  have m (k : Nat) (e : scan a n k=true) (i : Nat) (p : i≤k) :
      tree a (run a i) n=true := by
    induction k with
    | zero => rw [show i=0 by omega];exact e
    | succ k ih =>
      rw [scan,Bool.and_eq_true] at e
      by_cases l : i=k+1
      · rw [l];exact e.2
      exact ih e.1 (by omega)
  exact fun _ l u _ d _ p => sound (m n h _ p) l u d

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem sample : Check 2147483647 38 := verify _ _ (by decide +kernel)
#print axioms sample
end GuardTreeTest

namespace GuardTreeTest
open GuardSwitch CrossScale
theorem first39 : Check 2147483647 38 ∧ ¬Check 2147483647 39 ∧
    run 1811939327 34=run 2147483647 39 := by
  have h : run 1811939327 34=run 2147483647 39 := by decide +kernel
  exact ⟨sample,fun c => c 1811939327 (by decide) (by decide) 34 (by decide) 39 (by decide) h,h⟩
#print axioms first39
end GuardTreeTest
