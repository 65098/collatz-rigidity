import ForestQuietRect
namespace ForestQuietOrder
open Finset

theorem split (X Y : Finset ℕ) (f : ℕ → ℕ) :
    ∃ A⊆X,∃ B⊆Y,X.card≤2*A.card ∧ Y.card≤2*B.card ∧
      ∀ x∈A,∀ y∈B,∀ u∈A,∀ v∈B,(f x<f y ↔ f u<f v) := by
  let P (n : ℕ) := X.card ≤ 2*(X.filter fun x => f x ≤ n).card
  have ex : ∃ n,P n := by
    refine ⟨X.sup f,?_⟩
    unfold P
    rw [filter_true_of_mem (fun x hx => le_sup (f := f) hx)]
    omega
  let m := Nat.find ex
  have lo : P m := Nat.find_spec ex
  have hi : X.card ≤ 2*(X.filter fun x => ¬f x<m).card := by
    have e := card_filter_add_card_filter_not (s := X) (fun x => f x<m)
    by_cases z : m=0
    · simp [z];omega
    have a : ¬P (m-1) := Nat.find_min ex (show m-1<m by omega)
    have u : (X.filter fun x => f x<m) = (X.filter fun x => f x≤m-1) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right (fun _ => by omega)
    unfold P at a
    rw [u] at e
    omega
  have e := card_filter_add_card_filter_not (s := Y) (fun y => m<f y)
  by_cases q : Y.card ≤ 2*(Y.filter fun y => m<f y).card
  · refine ⟨_,filter_subset _ X,_,filter_subset _ Y,lo,q,?_⟩
    intro x hx y hy u hu v hv
    exact iff_of_true (lt_of_le_of_lt (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      (lt_of_le_of_lt (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  · have w : Y.card ≤ 2*(Y.filter fun y => ¬m<f y).card := by omega
    refine ⟨_,filter_subset _ X,_,filter_subset _ Y,hi,w,?_⟩
    intro x hx y hy u hu v hv
    have h := (mem_filter.mp hx).2
    have j := (mem_filter.mp hy).2
    have k := (mem_filter.mp hu).2
    have l := (mem_filter.mp hv).2
    omega

open Lean in
run_cmd do
  let n := `ForestQuietOrder.split
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Nat.find_min,`Finset.card_filter_add_card_filter_not] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietOrder
