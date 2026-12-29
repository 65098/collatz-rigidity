import ShellInput
import UnitEntry
import RecordTree

/-! Transfer from finite trees of actual first entrances to the incoming mass. -/
namespace ShellRow
open Finset Q1Retention CrossScale RecordShare PeriodMoment UnitEntry
noncomputable section
variable {x i j b : ℕ} {C : ℝ}

theorem first (p : 0<x) (g : Function.Injective (run x))
    (a : S^[j] b = S^[i] x)
    (e : ∀ m n, i=m+1 → j=n+1 → S^[n] b ≠ S^[m] x) : enters x b i j := by
  refine ⟨a,?_⟩
  intro k hk d h
  have t : j-k+d = i := by
    apply inj p g
    dsimp
    rw [Function.iterate_add_apply,←h,←Function.iterate_add_apply,
      Nat.sub_add_cancel hk.le,a]
  apply e (j-1-k+d) (j-1) (by omega) (by omega)
  rw [Function.iterate_add_apply,←h,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]

theorem row (o : x%2=1) (g : Function.Injective (run x))
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ enters x b i j) →
      (∑ b ∈ B, weight b j / (b:ℝ)) ≤ C) : f x i j ≤ C := by
  have p : 0<x := by omega
  rcases i with _|i
  · rw [f,←sum_singleton (f:=v j)]
    apply RecordTree.bound (by simpa using o)
    intro B h
    apply u
    intro b hb
    exact ⟨(h b hb).1,first p g (mem_singleton.mp (h b hb).2) (by intros; omega)⟩
  rcases j with _|j
  · rw [f,←sum_singleton (f:=v 0)]
    apply RecordTree.bound (by simpa using PeriodSpine.oddIter p o (i+1))
    intro B h
    apply u
    intro b hb
    exact ⟨(h b hb).1,first p g (mem_singleton.mp (h b hb).2) (by intros; omega)⟩
  rw [f,sub_le_iff_le_add]
  apply RecordTree.layer (PeriodSpine.oddIter p o _)
  intro A hA
  let D := A.erase (S^[i] x)
  have d : (∑ y ∈ D, w y * v j y) ≤ C := by
    apply RecordTree.weighted (fun y hy => (hA y (mem_of_mem_erase hy)).1)
    · intro y hy
      have := (hA y (mem_of_mem_erase hy)).1
      exact (Real.exp_pos _).le.trans (low_one y (by omega))
    intro B hB
    apply le_trans _ (u B (by
      intro b hb
      obtain ⟨ob,m⟩ := hB b hb
      refine ⟨ob,first p g ?_ ?_⟩
      · rw [Function.iterate_succ_apply']
        exact (hA _ (mem_of_mem_erase m)).2
      intro r s v t
      rw [←Nat.succ.inj v,←Nat.succ.inj t]
      exact (mem_erase.mp m).1))
    apply le_of_eq
    apply sum_congr rfl
    intro b _
    rw [weight,weight,prod_range_succ]
    ring
  by_cases e : S^[i] x ∈ A
  · rw [←sum_erase_add _ _ e]
    exact add_le_add_left d _
  · rw [show D=A from erase_eq_of_notMem e] at d
    apply d.trans
    exact le_add_of_nonneg_right (mul_nonneg
      ((Real.exp_pos _).le.trans (low_one _ (orbitPos x p i))) (v_nonneg ..))

open ShellInput

theorem rows {I : Finset ℕ} {d : ℕ → ℕ}
    (o : x%2=1) (g : Function.Injective (run x))
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ place x b ∈ I ∧
      enters x b (place x b) (d (place x b))) →
      (∑ b ∈ B, weight b (d (place x b)) / (b:ℝ)) ≤ C) :
    (∑ t ∈ I, f x t (d t)) ≤ C := by
  induction I using Finset.induction_on generalizing C with
  | empty => simpa using u ∅ (by simp)
  | @insert t I h ih =>
    rw [sum_insert h,add_comm,←le_sub_iff_add_le]
    apply ih
    intro B hB
    rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
    apply row o g
    intro A hA
    have e : ∀ b ∈ A, place x b = t := by
      intro b hb
      have v : ∃ j, enters x b (place x b) j :=
        Classical.epsilon_spec (show ∃ i j, enters x b i j from ⟨_,_,(hA b hb).2⟩)
      exact (unique g v.choose_spec (hA b hb).2).1
    have dis : Disjoint A B := by
      refine disjoint_left.mpr (fun b a b' => h ?_)
      rw [←e b a]
      exact (hB b b').2.1
    have r := u (A ∪ B) (by
      intro b hb
      rcases mem_union.mp hb with a|a
      · rw [e b a]
        exact ⟨(hA b a).1,mem_insert_self ..,(hA b a).2⟩
      exact ⟨(hB b a).1,mem_insert_of_mem (hB b a).2.1,(hB b a).2.2⟩)
    rw [sum_union dis] at r
    rw [le_sub_iff_add_le]
    apply le_trans _ r
    exact add_le_add_left (le_of_eq (sum_congr rfl fun b hb => by rw [e b hb])) _

theorem budget {I : Finset ℕ} {L : ℕ} (l : 64 ≤ L)
    (o : x%2=1) (g : Function.Injective (run x))
    (m : ∀ i ∈ I, i ∉ bad x L) (d : ℕ → ℕ) :
    (∑ i ∈ I, f x i (d i)) ≤ cost L := by
  apply rows o g
  intro B h
  exact ShellInput.tail l (by omega : 0<x) g (i:=place x) (j:=d)
    (fun b hb => ⟨(h b hb).1,(h b hb).2.2⟩) (fun b hb => m _ (h b hb).2.1)

#print axioms row
#print axioms budget
end
end ShellRow
