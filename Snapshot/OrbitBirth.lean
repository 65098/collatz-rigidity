-- Lean 4.19 / 4.30-rc2. Refining one shell splits a binary transition exactly.
import OrbitLeak
namespace OrbitBirth
open OrbitLeak GateTest PrimitiveRoots OrbitWindows OrbitPower Classical WordCover OddCharge

def Island (x : Nat) :=
  (Converges x ↔ Converges (x+1)) ∧ ¬(Converges x ↔ Converges (2*x+1))
def Down (N t : Nat) := N≤t ∧ t%2=0 ∧ Converges t ∧ ¬Converges (t+1)
noncomputable def islands (N : Nat) := tally (fun x => N≤x ∧ Island x) (2*N)
noncomputable def down (N : Nat) := tally (Down N) (2*N)
noncomputable def live (N : Nat) := tally (fun t => N≤t ∧ Converges t) (2*N)

theorem split (N : Nat) :
    shell (2*N) = shell N + islands N ∧
    live (2*N)+down (2*N)=2*live N+born (2*N) ∧
    islands N≤born (2*N)+down (2*N) := by
  have aux (k : Nat) :
      tally (fun t => 2*N≤t ∧ Boundary t) (2*k) =
        tally (fun t => N≤t ∧ Boundary t) k + tally (fun t => N≤t ∧ Island t) k ∧
      tally (fun t => 2*N≤t ∧ Converges t) (2*k)+tally (Down (2*N)) (2*k)=
        2*tally (fun t => N≤t ∧ Converges t) k+tally (Up (2*N)) (2*k) ∧
      tally (fun t => N≤t ∧ Island t) k ≤ tally (Up (2*N)) (2*k)+tally (Down (2*N)) (2*k) := by
    induction k with
    | zero => simp [tally,bill]
    | succ k ih =>
      have h : Converges (2*k) ↔ Converges k := OrbitAnchor.shift k 1
      have r : Converges (2*k+1+1) ↔ Converges (k+1) := OrbitAnchor.shift (k+1) 1
      have v : 2*N≤2*k ↔ N≤k := by omega
      have w : 2*N≤2*k+1 ↔ N≤k := by omega
      rw [Nat.mul_succ]
      unfold tally at ih ⊢
      simp only [bill]
      by_cases l : N≤k <;> by_cases a : Converges k <;> by_cases b : Converges (2*k+1) <;>
        by_cases c : Converges (k+1) <;>
        simp only [Boundary, Island, Down, Up, v,w,h,r,show 2*k%2=0 by omega,
          show (2*k+1)%2=1 by omega,l,a,b,c,bit] at ih ⊢ <;> simp at ih ⊢ <;> omega
  exact aux (2*N)

theorem upBound (N : Nat) :
    shell (2*N)+live (2*N)+shell N ≤ 2*(shell N+live N)+2*born (2*N) := by
  have := split N
  omega
theorem downBound (N : Nat) :
    shell (2*N)+2*live N+shell N ≤ 2*shell N+live (2*N)+2*down (2*N) := by
  have := split N
  omega
#print axioms split
end OrbitBirth
