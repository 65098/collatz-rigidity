import FloorBranchFinite
import FloorBranchWindow

namespace FloorBranchCycle
open Finset CrossScale Clock24 Q1Retention FloorAtomTail EventualMinimum
variable {a i j : ℕ}

theorem mono (p : 0<a) (i : ℕ) : minimum a ≤ minimum (S^[i] a) := by
  obtain ⟨d,_,e⟩ := reach a p i
  rw [←e]
  exact EventualLate.tail a d

theorem unit (o : a%2=1) (i : ℕ) : S^[i+1] a%3≠0 := by
  have t := tpos a (by omega)
  have u : T a % 3 ≠ 0 := by unfold T; split <;> omega
  obtain ⟨p,w,d,f⟩ := description (T a) t
  obtain ⟨j,_,q⟩ := reach _ p i
  have h : run (T a) (d+j) = S^[i+1] a := by
    rw [Clock24.shifted,f,Function.iterate_succ_apply]
    exact q
  exact h ▸ GateTest.unit _ (d+j) u

theorem stats (o : a%2=1) (r : S^[j] a=a) (t : i ∈ Icc 1 j) :
    S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ minimum (S^[i] a)=minimum a := by
  obtain ⟨p,l⟩ := mem_Icc.mp t
  have u := unit o (i-1)
  rw [Nat.sub_add_cancel p] at u
  have z : 0<a := by omega
  refine ⟨PeriodSpine.oddIter z o i,u,le_antisymm ?_ (mono z _)⟩
  have v := mono (orbitPos a z i) (j-i)
  rwa [←Function.iterate_add_apply,Nat.sub_add_cancel l,r] at v

theorem simple (r : S^[j] a=a) (f : ∀ i, 0 < i → i < j → S^[i] a≠a) :
    Set.InjOn (fun i => S^[i] a) ↑(Icc 1 j) := by
  have aux {i k : ℕ} (l : 0 < i) (h : i<k) (p : k ≤ j) (e : S^[i] a = S^[k] a) : False := by
    apply f (j-k+i) (by omega) (by omega)
    rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.sub_add_cancel p,r]
  intro i hi k hk e
  obtain ⟨s,t⟩ := mem_Icc.mp hi
  obtain ⟨u,v⟩ := mem_Icc.mp hk
  rcases lt_trichotomy i k with h|h|h
  · exact (aux s h v e).elim
  · exact h
  exact (aux u h t e.symm).elim

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {a j : ℕ}, a%2=1 → 0<j → S^[j] a=a →
    (∀ i, 0 < i → i < j → S^[i] a≠a) →
    (∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*mass (minimum a) := by
  obtain ⟨D,d,v⟩ := FloorBranchFinite.bound
  exact ⟨D,d,fun o _ r f => v (Subset.refl _) (simple r f) (fun _ t => stats o r t)⟩

#print axioms bound
end FloorBranchCycle
