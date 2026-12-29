import ScaleMatching

namespace MatchingCluster
open GuardClockReuse ScaleMatching

/-- Since both orders of each pair occur, the strict inequality bounds
the diameter of the set of first coordinates by less than D. -/
theorem cluster {h n D B r : ℕ} {S : Finset (ℕ × ℕ)}
    (f : Fits h n) (m : Matching h n S) (p : 0 < D)
    (b : 2^(n+2) ≤ B*D) (l : B*r < S.card) :
    ∃ R : Finset (ℕ × ℕ), R ⊆ S ∧ r < R.card ∧
      ∀ x ∈ R, ∀ y ∈ R, x.1 < y.1+D := by
  let color := fun x : ℕ × ℕ => x.1 / D
  have bounded (x) (a : x ∈ S) : color x ∈ Finset.range B := by
    obtain ⟨t,u,v,w⟩ := m.1 x a
    have g := location f (y:=x.1) (z:=x.2) ⟨t,u,v.1,w⟩
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (g.1.2.trans_le b))
  have someColor : ∃ j ∈ Finset.range B, r < (S.filter (fun x => color x = j)).card := by
    by_contra! no
    have q := Finset.sum_le_sum no
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem bounded,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at q
    exact l.not_ge q
  obtain ⟨j,_,a⟩ := someColor
  refine ⟨_, Finset.filter_subset _ S,a,?_⟩
  intro x hx y hy
  have e : x.1 / D = y.1 / D :=
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have u := Nat.mod_add_div x.1 D
  have v := Nat.mod_add_div y.1 D
  rw [e] at u
  have := Nat.mod_lt x.1 p
  omega

open Lean in
run_cmd do
  let n := `MatchingCluster.cluster
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`GuardClockReuse.location, `Finset.sum_card_fiberwise_eq_card_filter] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end MatchingCluster
