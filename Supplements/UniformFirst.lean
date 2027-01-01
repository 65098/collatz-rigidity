import EightArms
import OrdinaryFirst
namespace UniformFirst
open LandingLift OrdinaryFirst CrossScale
theorem low {x b : Nat} (h : Hits 8 x b) (a : 8<x) (p : x%3 ≠ 0) :
    b=5 ∨ b=7 ∨ b=8 := by
  obtain ⟨i,e,v,g⟩ := h
  cases i with
  | zero => change x=b at e;omega
  | succ i =>
    have q : run (run x i) 1=b := e
    rw [←q] at v ⊢
    exact EightArms.hits8 _ (g i (by omega)) (EightArms.unitRun p i) v

theorem ordinary {x b : Nat} (h : OrdinaryHit x b) (a : 8<x) (p : x%3 ≠ 0) :
    b=5 ∨ b=7 ∨ b=8 :=
  low ((same x b).mp h) a p

theorem interval {x b : Nat} (h : OrdinaryHit x b) :
    (0<x ↔ 1≤b ∧ b≤8) := by
  obtain ⟨i,e,v,g⟩ := (same x b).mp h
  cases i with
  | zero => change x=b at e;omega
  | succ i =>
    have q : 8<x := g 0 (by omega)
    have u := g i (Nat.lt_succ_self i)
    rw [run] at e
    unfold T at e
    split at e <;> omega
theorem zeroCase : OrdinaryHit 0 0 := ⟨0,rfl,by decide,by intro i;omega⟩
#print axioms low
#print axioms ordinary
#print axioms interval
#print axioms zeroCase
end UniformFirst
