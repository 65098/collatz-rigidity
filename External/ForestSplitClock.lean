import ForestOddEarlyJoint

namespace ForestSplitClock
open Clock24 CrossScale Finset ForestOddRank

theorem splitTime {r u p : ℕ} {A : Finset ℕ} {f : ℕ → ℕ} (N : A.Nonempty)
    (P : ∀ x∈A,x%2^r=f x%2^r) (S : ∀ x∈A,∀ y∈A,x+f y=y+f x)
    (D : ∀ x∈A,0<(ForestOddDistance.diff x (f x) u p).card)
    (L : ∀ x∈A,odds x u=p ∧ odds (f x) u=p) :
    ∃ d,r≤d ∧ d<u ∧ ∀ x∈A,x%2^d=f x%2^d ∧ run x d%2≠run (f x) d%2 := by
  obtain ⟨x,X⟩ := N
  have fail : ∃ j,j<u ∧ run x j%2≠run (f x) j%2 := by
    by_contra! eq
    have e := ForestMixedPrefix.converse eq
    have diff := D x X
    rw [←(L x X).1] at diff
    obtain ⟨i,I⟩ := card_pos.mp diff
    obtain ⟨_,ne⟩ := mem_filter.mp I
    apply ne
    unfold stamp
    apply sum_congr rfl
    intro j J
    have l := mem_range.mp J
    rw [(ForestMixedPrefix.prefix e j l.le).1,eq j l]
  let d := Nat.find fail
  obtain ⟨du,ne⟩ := Nat.find_spec fail
  have pre : ∀ j<d,run x j%2=run (f x) j%2 := by
    intro j J
    exact by_contra fun b => Nat.find_min fail J ⟨J.trans du,b⟩
  have lo : r≤d := le_of_not_gt fun l => ne ((ForestMixedPrefix.prefix (P x X) d l.le).2 l)
  refine ⟨d,lo,du,?_⟩
  intro y Y
  have eq := S x X y Y
  have w : Nat.ModEq (2^d) x (f x) := ForestMixedPrefix.converse pre
  have v : Nat.ModEq (2^d) y (f y) := by
    have a := w.add_right (f y)
    rw [eq,add_comm (f x)] at a
    exact Nat.ModEq.add_right_cancel' _ a
  refine ⟨v,fun b => ?_⟩
  have q : Nat.ModEq (2^(d+1)) y (f y) := by
    apply ForestMixedPrefix.converse
    intro j J
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ J) with l|rfl
    · exact (ForestMixedPrefix.prefix v j l.le).2 l
    exact b
  have a := q.add_right (f x)
  rw [←eq,add_comm (f y)] at a
  have z : Nat.ModEq (2^(d+1)) x (f x) := Nat.ModEq.add_right_cancel' _ a
  exact ne ((ForestMixedPrefix.prefix z d (by omega)).2 (by omega))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSplitClock.splitTime, #[`ForestMixedPrefix.prefix,`ForestMixedPrefix.converse])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSplitClock
