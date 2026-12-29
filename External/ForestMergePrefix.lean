import ForestLotMerge

namespace ForestMergePrefix
open Clock24 CrossScale Finset

theorem share {V : Finset ℕ} (X : ℕ → ℕ) (r m : ℕ) (h : 2^(r+m)<V.card) :
    ∃ W⊆V,2^m<W.card ∧ ∀ i∈W,∀ j∈W, X i%2^r=X j%2^r := by
  let F := fun a => V.filter fun i => X i%2^r=a
  have pick : ∃ a∈range (2^r), 2^m < (F a).card := by
    by_contra! b
    apply h.not_ge
    calc
      V.card ≤ ((range (2^r)).biUnion F).card :=
        card_le_card fun i u => mem_biUnion.mpr
          ⟨_,mem_range.mpr (Nat.mod_lt (X i) (Nat.two_pow_pos r)),mem_filter.mpr ⟨u,rfl⟩⟩
      _ ≤ ∑ a∈range (2^r), (F a).card := card_biUnion_le
      _ ≤ ∑ _a∈range (2^r), 2^m := sum_le_sum b
      _ = _ := by simp [pow_add]
  obtain ⟨a,_,p⟩ := pick
  exact ⟨F a,filter_subset _ _,p,fun _ i _ j =>
    (mem_filter.mp i).2.trans (mem_filter.mp j).2.symm⟩

theorem early {x y r t : ℕ} (lt : x<y) (e : x%2^r=y%2^r) (l : t≤r) :
    run x t < run y t ∧ odds x t=odds y t := by
  have eq : x%2^t=y%2^t := by
    rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 l),e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]
  have X := Nat.mod_add_div x (2^t)
  have Y := Nat.mod_add_div y (2^t)
  rw [←eq] at Y
  have u : x/2^t < y/2^t := by
    by_contra! h
    have := Nat.mul_le_mul_left (2^t) h
    omega
  have a := DeepFork.shadow (x%2^t) (x/2^t) t
  have b := DeepFork.shadow (x%2^t) (y/2^t) t
  rw [X] at a
  rw [Y] at b
  rw [a.2,b.2,a.1,b.1]
  exact ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left u (by positivity)) _,rfl⟩

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestMergePrefix.share, #[`Finset.card_biUnion_le, `Finset.sum_le_sum]),
      (`ForestMergePrefix.early, #[`DeepFork.shadow, `Nat.mod_mod_of_dvd, `Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMergePrefix
