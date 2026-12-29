-- Lean 4.19.0, compiled against CollatzResearch/Proofs/ReverseExact.
import PrimitiveRoots
import Proofs.ReverseExact

namespace PrimitiveAll
open PrimitiveRoots ReverseSieve CrossScale Clock24 WordCover
open Classical

def Pass (x : Nat) := x%3≠0 ∧ ∀ r, Valid r → x%modulus r≠r.residue

theorem allDepth {x : Nat} (p : MinimalUnit x) : Pass x := by
  refine ⟨p.1,?_⟩
  intro r h e
  obtain ⟨y,u,g,t⟩ := (exactDepth x r.depth).mpr ⟨r,h,rfl,e⟩
  exact Nat.not_lt_of_ge (noGrowth p y _ u g) t

theorem avoid (d : Nat) (h : 216≤d) : 2^d ≤ 600*tally Pass (2^d) := by
  apply Nat.le_trans (explicitBound d h)
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro i _
  by_cases p : MinimalUnit i
  · simp [bit,p,allDepth p]
  · simp [bit,p]

theorem everyTable (l : List Row) (valid : ∀ r∈l, Valid r)
    (d : Nat) (h : 216≤d) :
    2^d ≤ 600*tally (fun x => x%3≠0 ∧ Allowed l x) (2^d) := by
  apply Nat.le_trans (avoid d h)
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro i _
  by_cases p : Pass i
  · have a : Allowed l i := fun r m => p.2 r (valid r m)
    simp [bit,a,p.1]
    split <;> omega
  · simp [bit,p]

#print axioms allDepth
#print axioms avoid
#print axioms everyTable
end PrimitiveAll
