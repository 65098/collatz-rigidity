import ForestRadixWeight
namespace ForestRadixPath
open Finset ForestRadixLift ForestRadixWeight

theorem exactCount (A : Finset ℕ) (f : ℕ → ℕ) (k x : ℕ) :
    misses A f k (x%3^k)=((range k).filter fun j => (kids A f j (x%3^j)).card≠3).card := by
  induction k with
  | zero => simp [misses]
  | succ k ih =>
    rw [misses,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ k)),ih,range_add_one]
    by_cases e : (kids A f k (x%3^k)).card=3
    · simp [filter_insert,e]
    · simp [filter_insert,e]

theorem incomplete (A : Finset ℕ) (f : ℕ → ℕ) (j x : ℕ) :
    (kids A f j (x%3^j)).card≠3 ↔ ∃ d<3,∀ u∈A,f u%3^(j+1)≠x%3^j+3^j*d := by
  constructor
  · intro h
    by_contra! all
    let g (d : ℕ) := x%3^j+3^j*d
    have s : (range 3).image g ⊆ kids A f j (x%3^j) := by
      intro y hy
      obtain ⟨d,p,rfl⟩ := mem_image.mp hy
      obtain ⟨u,v,e⟩ := all d (mem_range.mp p)
      refine mem_filter.mpr ⟨mem_image.mpr ⟨u,v,e⟩,?_⟩
      simp [g,Nat.add_mul_mod_self_left]
    have i : Function.Injective g := by
      intro a b h
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^j) (Nat.add_left_cancel h)
    have e := eq_of_subset_of_card_le s (by
      rw [card_image_of_injective _ i,card_range]
      exact ForestRadixLift.cap ..)
    apply h
    rw [←e,card_image_of_injective _ i,card_range]
  rintro ⟨d,l,w⟩ h
  obtain ⟨u,p,q⟩ := ForestRadixLift.complete h d l
  exact w u p q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixPath.exactCount, #[`ForestRadixWeight.misses,`Nat.mod_mod_of_dvd]),
      (`ForestRadixPath.incomplete, #[`ForestRadixLift.complete,`ForestRadixLift.cap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRadixPath
