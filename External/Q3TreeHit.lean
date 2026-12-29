import Q3FiniteTree
namespace Q3TreeHit
open Finset PeriodMoment Q1Retention
noncomputable section

theorem first {x z j : ℕ} (e : S^[j] z=x) (m : ∀ i<j, S^[i] z≠x) :
    Set.InjOn (fun i => S^[i] z) ↑(range j) := by
  have aux {a b : ℕ} (p : a<b) (q : b<j) (u : S^[a] z=S^[b] z) : False := by
    have g := congrArg (S^[j-b]) u
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.sub_add_cancel q.le,e] at g
    exact m _ (by omega) g
  intro a A b B u
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim (aux l (mem_range.mp B) u)
  · exact l
  · exact False.elim (aux l (mem_range.mp A) u.symm)

theorem total (x n : ℕ) (A : Finset ℕ) (o : x%2=1)
    (p : ∀ z∈A, z%2=1 ∧ ∃ j≤n, S^[j] z=x) :
    Real.exp (-Q1SparseRun.cost 0 /3) * (∑ z∈A, 1/(z:ℝ)) ≤ ∑ j∈range (n+1), v j x := by
  classical
  have H : ∀ z : ℕ, ∃ j : ℕ, z∈A → j≤n ∧ S^[j] z=x ∧ ∀ i<j, S^[i] z≠x := by
    intro z
    by_cases u : z∈A
    · obtain ⟨j,r,s⟩ := (p z u).2
      have h : ∃ i, S^[i] z=x := ⟨j,s⟩
      exact ⟨Nat.find h,fun _ => ⟨(Nat.find_min' h s).trans r,Nat.find_spec h,
        fun _ b => Nat.find_min h b⟩⟩
    · exact ⟨0,fun t => False.elim (u t)⟩
  choose f b using H
  rw [mul_sum,←sum_fiberwise_of_maps_to (t:=range (n+1)) (g:=f)
    (fun z r => mem_range.mpr (Nat.lt_succ_of_le (b z r).1))]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (Q3FiniteTree.tree x j (A.filter fun z => f z=j) o (by
    intro z u
    obtain ⟨a,e⟩ := mem_filter.mp u
    exact ⟨(p z a).1,e ▸ (b z a).2.1⟩))
  refine sum_le_sum fun z u => ?_
  obtain ⟨a,e⟩ := mem_filter.mp u
  have d := (p z a).1
  rw [←e,mul_one_div]
  exact div_le_div_of_nonneg_right
    (retained (x:=z) (by omega) _ 0 (first (b z a).2.1 (b z a).2.2)
      (fun _ _ => Nat.zero_le _)) (by positivity)
#print axioms total
end
end Q3TreeHit
