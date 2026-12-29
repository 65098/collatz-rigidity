import ForestJumpSize
namespace ForestJumpFiber
open Finset

theorem cap (T : Finset ℕ) (v : ℕ → ℤ) (a : ℤ) {D H : ℕ} (p : 0<D)
    (s : ∀ x∈T, (D:ℤ) ∣ v x-a)
    (h : ∀ x∈T,∀ y∈T,x≠y → v x≠v y ∧ |v x-v y|≤(H:ℤ)) :
    T.card≤H/D+1 := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨z,w,m⟩ := exists_min_image T v ne
  let f (x : ℕ) := ((v x-v z)/D).toNat
  have eq (x) (hx : x∈T) : (f x:ℤ)*D=v x-v z := by
    have d := dvd_sub (s x hx) (s z w)
    rw [sub_sub_sub_cancel_right] at d
    unfold f
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (m x hx)) (by positivity))]
    exact Int.ediv_mul_cancel d
  rw [←card_range (H/D+1)]
  apply card_le_card_of_injOn f
  · intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le p).mpr
    zify
    rw [eq x hx]
    by_cases e : x=z
    · simp [e]
    exact (abs_le.mp (h x hx z w e).2).2
  · intro x hx y hy e
    by_contra b
    apply (h x hx y hy b).1
    have t := eq x hx
    rw [e,eq y hy] at t
    omega

open Lean in
run_cmd do
  let n := `ForestJumpFiber.cap
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.exists_min_image,`Finset.card_le_card_of_injOn,`Int.ediv_mul_cancel] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJumpFiber
