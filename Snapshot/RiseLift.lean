-- Lean 4.19 / 4.30.0-rc2. Simultaneous verification for a whole progression.
import RiseGain
import GuardTreeTest
namespace RiseLift
open GuardSwitch CrossScale Clock24 StableEntry GuardTreeTest

-- Test the constant and the coefficient of the ray (a+A*n,z+Z*n).
def ray (a A z Z : Nat) : Nat → Bool
  | 0 => decide (a≤z ∧ A≤Z)
  | n+1 =>
    if 3^(n+1)*a<2^(n+1)*(z+1) ∧ 3^(n+1)*A≤2^(n+1)*Z then true
    else decide (a≤z ∧ A≤Z ∧ Z%9=0) && ray a A (2*z) (2*Z) n &&
      (if z%9=2 ∨ z%9=8 then ray a A ((2*z-1)/3) (2*(Z/3)) n else true)

theorem plus {a A z Z : Nat} (l : a≤z) (r : A≤Z) (n : Nat) : a+A*n≤z+Z*n :=
  Nat.add_le_add l (Nat.mul_le_mul_right _ r)

theorem treeRay {a A z Z n : Nat} (g : ray a A z Z n=true) (m : Nat) :
    tree (a+A*m) (z+Z*m) n=true := by
  induction n generalizing z Z with
  | zero =>
    simp [ray] at g
    simp [tree,plus g.1 g.2 m]
  | succ n ih =>
    rw [ray] at g
    rw [tree]
    split
    · rfl
    next fail =>
      split at g
      next ok =>
        apply False.elim;apply fail
        rw [Nat.add_right_comm z, Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
        exact Nat.add_lt_add_of_lt_of_le ok.1 (Nat.mul_le_mul_right _ ok.2)
      next =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at g
        obtain ⟨⟨⟨l,r,w⟩,p⟩,q⟩ := g
        have eq : Z*m=9*((Z/9)*m) := by
          have := Nat.mod_add_div Z 9
          rw [← Nat.mul_assoc,show 9*(Z/9)=Z by omega]
        have u : (z+Z*m)%9=z%9 := by rw [eq,Nat.add_mul_mod_self_left]
        simp only [Bool.and_eq_true,decide_eq_true_eq,u]
        refine ⟨⟨plus l r m,?_⟩,?_⟩
        · rw [Nat.mul_add,← Nat.mul_assoc]
          exact ih p
        split
        next h =>
          have v : 2*(Z/3)*m=6*((Z/9)*m) := by
            have := Nat.mod_add_div Z 9
            rw [← Nat.mul_assoc 6,show 2*(Z/3)=6*(Z/9) by omega]
          rw [show (2*(z+Z*m)-1)/3=(2*z-1)/3+2*(Z/3)*m by rw [eq,v];omega]
          exact ih (by simpa only [if_pos h] using q)
        · rfl

def test (a A n z Z : Nat) : Nat → Bool
  | 0 => ray a A z Z n
  | t+1 => ray a A z Z n && decide (Z%2=0) &&
    test a A n (T z) ((if z%2=0 then 1 else 3)*(Z/2)) t

theorem next {z Z : Nat} (p : Z%2=0) (m : Nat) :
    T (z+Z*m)=T z+(if z%2=0 then 1 else 3)*(Z/2)*m := by
  have d : Z*m=2*((Z/2)*m) := by rw [← Nat.mul_assoc,show 2*(Z/2)=Z by omega]
  rw [d,Nat.mul_assoc]
  simp only [T]
  split <;> split <;> omega

theorem sound {a A n : Nat} (h : test a A n a A n=true) (m : Nat) : Check (a+A*m) n := by
  have v {z Z t i : Nat} (p : test a A n z Z t=true) (r : i≤t) :
      tree (a+A*m) (run (z+Z*m) i) n=true := by
    induction t generalizing z Z i with
    | zero => rw [show i=0 by omega,run]; exact treeRay p m
    | succ t ih =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at p
      cases i with
      | zero => exact treeRay p.1.1 m
      | succ i =>
        rw [Nat.add_comm i 1,shifted,show run (z+Z*m) 1=T (z+Z*m) from rfl,next p.1.2]
        exact ih p.2 (by omega)
  exact fun _ l u _ d _ e => GuardTreeTest.sound (v h e) l u d
#print axioms treeRay
#print axioms sound
end RiseLift
