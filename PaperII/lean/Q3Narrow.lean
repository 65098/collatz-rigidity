import Q3Closed
namespace Q3Column
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem narrow (d : Finset I) (a q : I → ℕ) (H : Private q) :
    3 * distinct (fun i => if i ∈ d then 2 else 1) a q =
      2^(Fintype.card I-d.card) * 3^d.card * (3+d.card) := by
  have h := closed (fun i => if i ∈ d then 2 else 1) a q H
  have p : (∏ i, ((if i ∈ d then 2 else 1 : ℕ)+1)) =
      2^(Fintype.card I-d.card)*3^d.card := by
    rw [← prod_filter_mul_prod_filter_not _ (fun i => i ∈ d)]
    have e : univ.filter (fun i => i ∈ d) = d := by ext; simp
    have f : univ.filter (fun i => i ∉ d) = univ \ d := by ext; simp
    rw [e,f,mul_comm]
    congr 1
    · rw [prod_congr (s₂:=univ \ d) (g:=fun _ => (2:ℕ)) rfl (by
        intro i hi
        simp [(mem_sdiff.mp hi).2]),prod_const,card_sdiff_of_subset (subset_univ d),card_univ]
    · rw [prod_congr (s₂:=d) (g:=fun _ => (3:ℕ)) rfl (by
        intro i hi
        simp [hi]),prod_const]
  have s : (∑ i, (if i ∈ d then 2 else 1 : ℕ)*((if i ∈ d then 2 else 1 : ℕ)-1)) =
      d.card * 2 := by
    calc
      _ = ∑ i : I, if i ∈ d then 2 else 0 := by
        apply sum_congr rfl
        intro i _
        split <;> simp
      _ = _ := by
        rw [← sum_filter]
        simp
  rw [p,s] at h
  nlinarith [h]
end Q3Column
#print axioms Q3Column.narrow
