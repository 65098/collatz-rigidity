import ForestTernaryResult
namespace ForestRadixUnits
open Finset

theorem count (k : ℕ) : ((Finset.range (3^(k+1))).filter fun i => i%3≠0).card=2*3^k := by
  rw [pow_succ]
  have z : (range (3^k)).card = ((range (3^k*3)).filter fun i => i%3=0).card := by
    apply card_bij (fun i _ => i*3)
    · intro i hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    · intro i _ j _ e
      omega
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have := mem_range.mp a
    exact ⟨y/3,mem_range.mpr (by omega),by omega⟩
  have h := card_filter_add_card_filter_not (s:=range (3^k*3)) (fun i => i%3=0)
  rw [←z,card_range,card_range] at h
  change ((range (3^k*3)).filter fun i => ¬i%3=0).card=2*3^k
  omega

theorem upper {A : Finset ℕ} (f : ℕ → ℕ) (h : ∀ i∈A,f i%3≠0) (k : ℕ) :
    (A.image fun i => f i%3^(k+1)).card≤2*3^k := by
  rw [←count]
  apply card_le_card
  intro y hy
  obtain ⟨i,t,rfl⟩ := mem_image.mp hy
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  rw [Nat.mod_mod_of_dvd _ (by rw [pow_succ];exact dvd_mul_left _ _)]
  exact h i t

def units (k : ℕ) := (range (3^(k+1))).filter fun i => i%3≠0

theorem attain (k : ℕ) :
    (∀ i∈units k,id i%3≠0) ∧ ((units k).image fun i => id i%3^(k+1)).card=2*3^k := by
  refine ⟨fun _ hi => (mem_filter.mp hi).2,?_⟩
  have e : (units k).image (fun i => id i%3^(k+1)) = (units k).image id := by
    apply image_congr
    intro i hi
    exact Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)
  rw [e,image_id]
  exact count k

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixUnits.count, #[`Finset.card_bij,`Finset.card_filter_add_card_filter_not]),
      (`ForestRadixUnits.upper, #[`ForestRadixUnits.count,`Nat.mod_mod_of_dvd]),
      (`ForestRadixUnits.attain, #[`ForestRadixUnits.count,`Finset.image_congr])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRadixUnits
