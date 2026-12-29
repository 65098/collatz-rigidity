import RootLedger
import AncestorPressure

namespace FutureFloor
open CrossScale Clock24 FloorRoot GateTest RootLedger WordCover WordClasses

/-- Even when a source is divisible by three, its first odd operation
has ternary-unit output. Earlier halvings only strengthen the bound. -/
theorem absolute {a y : Nat} (g : Minimum a) (p : 0<y)
    (bad : ¬Converges y) : 2*a ≤ 3*y+1 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have t : ¬Converges (T y) := by
      intro e
      exact bad ((reach y 1).mpr e)
    have q : 0<T y := GateTest.pos y 1 p
    by_cases h : y%2=0
    · have u : T y=y/2 := by simp [T,h]
      have := ih (T y) (by omega) q t
      omega
    · have u : T y=(3*y+1)/2 := by simp [T,h]
      have := g.2.2.2 (T y) q (by omega) t
      omega

/-- Every reverse branch of every future point obeys both lower barriers. -/
def Barrier (a x : Nat) := ∀ i y j, run y j=run x i →
    2*a ≤ 3*y+1 ∧ (y%3≠0 → a≤y)

theorem barrier {a x : Nat} (g : Minimum a) (p : 0<x)
    (bad : ¬Converges x) : Barrier a x := by
  intro i y j e
  have py : 0<y := by
    apply Classical.byContradiction
    intro h
    have z (n : Nat) : run 0 n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [run,ih];rfl
    rw [show y=0 by omega,z] at e
    have := GateTest.pos x i p
    omega
  have b : ¬Converges y := by
    intro c
    have h := (reach y j).mp c
    rw [e] at h
    exact bad ((reach x i).mpr h)
  exact ⟨absolute g py b,fun h => g.2.2.2 _ py h b⟩

theorem allSuffixes {a x : Nat} (b : Barrier a x) (i k m : Nat)
    (e : run x i+1=3^k*m) :
    2*(a+1)*3^k ≤ 3*2^k*(run x i+1) := by
  have p : AncestorPressure.FloorAt (run x i) ((2*a+1)/3) := by
    intro y j h
    have := (b i y j h).1
    omega
  have u := AncestorPressure.trailing p e
  have r := Nat.mul_le_mul_left (3^k)
    (show 2*(a+1)≤3*((2*a+1)/3+1) by omega)
  apply Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_trans r _)
  rw [Nat.mul_left_comm, Nat.mul_assoc 3 (2^k)]
  exact Nat.mul_le_mul_left 3 u

theorem entrance {a x : Nat} (b : Barrier a x) (unit : x%3≠0) (i : Nat)
    (e : run x (i+1)=a) (ha : 1<a) : run x i=2*a := by
  have p := (b i _ 0 rfl).2 (GateTest.unit x i unit)
  rw [run] at e
  unfold T at e
  split at e <;> omega

theorem entranceTwo {a x : Nat} (b : Barrier a x) (unit : x%3≠0) (i : Nat)
    (e : run x (i+2)=a) (ha : 1<a) (r : a%9=5) : run x i=4*a := by
  have p := entrance b unit (i+1) e ha
  rw [run] at p
  unfold T at p
  split at p <;> omega
end FutureFloor
