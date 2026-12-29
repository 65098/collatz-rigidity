-- Lean 4.19 and 4.30.0-rc2. Exact bounded-clock minima on a full ray.
import RiseLift
import GuardGainTail

namespace CascadeMin
open CrossScale Clock24 GuardGainTail GuardSwitch RiseLift

def Z (n : Nat) := 647671754+3^82*n
def U (n : Nat) := 431781169+(2*3^81)*n
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

theorem test52 : ray 431781169 (2*3^81) 647671754 (3^82) 52=true := by decide +kernel

theorem least {x d n : Nat} (u : x%3≠0) (s : d≤52) (e : run x d=Z n) : U n≤x :=
  Nat.le_of_not_gt fun h => GuardTreeTest.sound (treeRay test52 n) h u s e

theorem edge (n : Nat) : (U n)%3≠0 ∧ run (U n) 1=Z n ∧ 3*(U n+1)=2*(Z n+1) := by
  change _ ∧ T (U n)=_ ∧ _
  unfold U Z
  unfold T;split <;> omega

theorem route {v n : Nat} (e : v=3^33+2^153*n) :
    run (3^6*v-1) 153=Z n := by
  have p : v%2^153=3^33 := by
    rw [e,Nat.add_mul_mod_self_left]
  have c := cascade p
  unfold RiseGain.Match at c
  have row : walk (3^33-1) 0 153=(647671754,82) := by decide +kernel
  rw [spec,Prod.mk.injEq,Nat.zero_add] at row
  rw [← c,e,show 3^33+2^153*n-1=(3^33-1)+2^153*n by omega,
    (DeepFork.shadow _ _ 153).2,row.1,row.2]
  rfl

theorem last {a k q n : Nat} (h : a+1=2^(k+6)*q) (e : 3^k*q=3^33+2^153*n) :
    run a (k+6+153)=Z n := by
  have v := RiseClock.climb h
  rw [Nat.pow_add,Nat.mul_comm (3^k),Nat.mul_assoc] at v
  rw [shifted,show run a (k+6)=3^6*(3^k*q)-1 by omega]
  exact route e
#print axioms test52
#print axioms least
#print axioms edge
#print axioms last
end CascadeMin
