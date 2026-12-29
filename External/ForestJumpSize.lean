import IslandPortRatioFineJoint

namespace ForestJumpSize
open ForestGateFamily ForestHiddenPrefix StripPoolSample StripPoolBlind GuardLinkPoolPhase

theorem bound {n k : ℕ} {f : ℕ → Sample n} {E W : Finset ℕ}
    {i x y : ℕ} {r : ℕ → ℕ → ℕ}
    (c : IslandPortRatioFineJoint.Complex f E W k) (g : ∀ z∈W, RowsAt f z E (r z))
    (u : i∈E) (s : x∈W) (t : y∈W) (ne : x≠y) (j : Fin (n+1)) (b : Bool) :
    let Y := (value (F f i) j b (r x i):ℤ)-value (F f i) j b (r y i)
    Y≠0 ∧ |Y|≤(2:ℤ)^(height n-k) := by
  obtain ⟨p,h,_⟩ := (g x s).1 i u
  obtain ⟨q,l,_⟩ := (g y t).1 i u
  have z := c x s y t ne i u i u _ p _ q h l j b
  have w := (c y t x s ne.symm i u i u _ q _ p l h j b).2
  have v := z.2
  have a := (z.1 j b).1
  unfold Apart StripFuzzySpan.Around at a
  dsimp only [value]
  rw [abs_le]
  rw [show (2:ℤ)^(height n-k)=((2^(height n-k):ℕ):ℤ) by push_cast; rfl]
  omega

theorem price {D Y : ℤ} (p : 0<D) (u : Y≠0) (h : D∣Y) : D≤|Y| := by
  apply le_trans (le_of_eq (abs_of_pos p).symm)
  exact Int.le_of_dvd (abs_pos.mpr u) (by
    rcases abs_choice Y with e|e <;> rw [e]
    · simpa only [abs_of_pos p] using h
    · simpa only [abs_of_pos p] using dvd_neg.mpr h)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestJumpSize.bound, #[`IslandPortRatioFineJoint.Complex,`ForestHiddenPrefix.RowsAt,
        `GuardLinkPoolPhase.value,`abs_le]),
      (`ForestJumpSize.price, #[`Int.le_of_dvd,`abs_choice])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestJumpSize
