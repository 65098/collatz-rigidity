import ForestOddChain

namespace ForestOddSeparate
open FloorVisits Clock24 CrossScale

theorem land {n m b x z : ℕ} (h : ForestOddChain.Chain n (m+1) b x z) :
    ∃ t,Landing (2^b) x z t := by
  induction m generalizing x with
  | zero =>
    cases h with
    | push tail step =>
      cases tail
      obtain ⟨_,t,_,_,L,_⟩ := step
      exact ⟨t,by simpa using L⟩
  | succ m ih =>
    cases h with
    | push tail step =>
      obtain ⟨_,t,_,_,L,_⟩ := step
      obtain ⟨u,R⟩ := ih tail
      refine ⟨t+u,by rw [shifted,L.1,R.1],R.2.1,?_⟩
      intro i I
      rcases lt_or_ge i t with l|l
      · exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right b _)).trans_lt (L.2.2 i l)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [shifted,L.1]
      exact R.2.2 j (by omega)

theorem separate {n m b x y z w : ℕ} (h : ForestOddChain.Chain n (m+1) b x z)
    (g : ForestOddChain.Chain n (m+1) b y w) (d : z≠w) : x≠y := by
  rintro rfl
  obtain ⟨_,L⟩ := land h
  obtain ⟨_,R⟩ := land g
  exact d (ForestTreeKey.unique L R).2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddSeparate.land, #[``shifted,`Nat.pow_le_pow_right]),
      (`ForestOddSeparate.separate, #[`ForestOddSeparate.land,`ForestTreeKey.unique])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddSeparate
