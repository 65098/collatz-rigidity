import LeftBranch

namespace LeftRay
open Finset EventualFloorFlow FloorRayTest FloorCanonical FloorAtomTail Q1Retention
open UnitUniform StreamEdge FloorGoodDensity

theorem simple {a b N j : ℕ} (q : exit N b) (e : S^[j] a=b) :
    Set.InjOn (fun i => S^[i] a) ↑(range (j+1)) := by
  have aux {i l : ℕ} (d : i<l) (h : i≤j) (r : S^[i] a=S^[l] a) : False := by
    apply LeftBranch.noReturn q (l-i-1)
    rw [←e,←Function.iterate_add_apply,
      show l-i-1+1+j=j-i+l by omega, Function.iterate_add_apply, ←r,
      ←Function.iterate_add_apply, Nat.sub_add_cancel h]
  intro i hi l hl r
  rcases lt_trichotomy i l with d|d|d
  · exact (aux d (Nat.le_of_lt_succ (mem_range.mp hi)) r).elim
  · exact d
  · exact (aux d (Nat.le_of_lt_succ (mem_range.mp hl)) r.symm).elim

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j X : ℕ}, exit N a → exit (2*N) b →
    a%3≠0 → least a=least x → S^[j] a=b → (∀ i ∈ Icc 1 j, S^[i] a ≤ X) →
    scaled x (2*N) ≤ 2*eta → depth b < j ∧
    (N:ℝ)*j ≤ (C:ℝ)*X*FloorGoodDensity.shell x N := by
  obtain ⟨C,c,f⟩ := FloorRayPeak.bound
  exact ⟨C,c,fun p q u h e => f p q u h e (simple q e)⟩

theorem height : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j X : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b → (∀ i ∈ Icc 1 j, S^[i] a ≤ X) →
    (N:ℝ)*j ≤ (C:ℝ)*X*FloorGoodDensity.shell x N := by
  obtain ⟨C,c,f⟩ := FloorRayPeak.height
  exact ⟨C,c,fun p q h e => f p q h e (simple q e)⟩

#print axioms simple
#print axioms bound
#print axioms height
end LeftRay
