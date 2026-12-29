-- Lean 4.19 / 4.30-rc2. Independent clocks 0 through 6 inclusive.
import IslandRules
namespace IslandArms
open OrbitBirth IslandRules CrossScale Clock24 GateTest WordCover

theorem exclude {x : Nat} (h : Island x) : x%4≠2 := by
  intro p
  let k := x/4
  have a : run x 2=3*k+2 := by
    have e : T x=2*k+1 := by unfold k T;split <;> omega
    change T (T x)=_
    rw [e];unfold T;split <;> omega
  have b : run (2*x+1) 3=3*k+2 := by
    have f : T (2*x+1)=4*(3*k+2) := by unfold k T;split <;> omega
    rw [show 3=1+2 by decide,shifted,show run (2*x+1) 1=4*(3*k+2) from f]
    exact PrimitiveRoots.halve 2 _
  apply h.2
  unfold Converges
  rw [reach x 2,reach (2*x+1) 3,a,b]

def slope (x i : Nat) := 3^odds x i * 2^(6-i)

theorem line (x i t : Nat) (h : i≤6) :
    run (x+64*(t+1)) i = run x i + slope x i*(t+1) := by
  have u : 64*(t+1)=2^i*(2^(6-i)*(t+1)) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h]
  rw [u,(DeepFork.shadow x _ i).2,slope,Nat.mul_assoc]

def check (r i j : Nat) : Bool :=
  let a := slope (2*r) i
  let b := slope (2*r+2) j
  let p := run (2*r) i+a
  let q := run (2*r+2) j+b
  decide (r%4=2 ∨ r%8=4 ∨ r=5 ∨ (a≤b ∧ p<q) ∨ (b≤a ∧ q<p))

set_option maxRecDepth 8192 in
theorem table : ((List.range 32).all fun r =>
    (List.range 7).all fun i => (List.range 7).all fun j => check r i j)=true := by
  decide +kernel

theorem apart {x : Nat} (p : Clean x) (l : 32≤x) (i j : Nat) (a : i≤6) (b : j≤6) :
    run (2*x) i ≠ run (2*x+2) j := by
  let r := x%32
  let t := x/32-1
  have w := List.all_eq_true.mp table r (List.mem_range.mpr (by unfold r;omega))
  have u := List.all_eq_true.mp w i (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u j (List.mem_range.mpr (by omega))
  have n := exclude p.1
  have m : r%4≠2 ∧ r%8≠4 ∧ r≠5 := by
    obtain ⟨g,f,d⟩ := p
    unfold r;omega
  change check r i j=true at v
  simp only [check,decide_eq_true_eq] at v
  rw [show 2*x+2=2*r+2+64*(t+1) by unfold t r;omega,
      show 2*x=2*r+64*(t+1) by unfold t r;omega,line _ _ _ a,line _ _ _ b,
      Nat.mul_succ,Nat.mul_succ (slope _ _)]
  rcases v with h|h|h|h|h
  · exact False.elim (m.1 h)
  · exact False.elim (m.2.1 h)
  · exact False.elim (m.2.2 h)
  · have := Nat.mul_le_mul_right t h.1
    omega
  · have := Nat.mul_le_mul_right t h.1
    omega
#print axioms apart
end IslandArms
