import ForestTernaryResult

namespace ForestRadixLift
open Finset

def levels (A : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) := A.image fun i => f i%3^k

def kids (A : Finset ℕ) (f : ℕ → ℕ) (k r : ℕ) :=
  (levels A f (k+1)).filter fun x => x%3^k=r

theorem sub (A : Finset ℕ) (f : ℕ → ℕ) (k r : ℕ) :
    kids A f k r ⊆ (range 3).image (fun d => r+3^k*d) := by
  intro x X
  obtain ⟨m,e⟩ := mem_filter.mp X
  have t : x<3^(k+1) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact Nat.mod_lt _ (by positivity)
  refine mem_image.mpr ⟨x/3^k,mem_range.mpr ?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm,←pow_succ])
  · rw [←e,Nat.mod_add_div]

theorem cap (A : Finset ℕ) (f : ℕ → ℕ) (k r : ℕ) : (kids A f k r).card≤3 :=
  (card_le_card (sub A f k r)).trans (card_image_le.trans (card_range 3).le)

theorem complete {A : Finset ℕ} {f : ℕ → ℕ} {k r : ℕ}
    (h : (kids A f k r).card=3) (d : ℕ) (l : d<3) :
    ∃ i∈A,f i%3^(k+1)=r+3^k*d := by
  have e := eq_of_subset_of_card_le (sub A f k r)
    (card_image_le.trans ((card_range 3).le.trans h.ge))
  have u : r+3^k*d ∈ kids A f k r := by
    rw [e]
    exact mem_image.mpr ⟨d,mem_range.mpr l,rfl⟩
  exact mem_image.mp (mem_filter.mp u).1

theorem cover (A : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    levels A f (k+1)⊆(levels A f k).biUnion (kids A f k) := by
  intro x X
  obtain ⟨i,I,rfl⟩ := mem_image.mp X
  exact mem_biUnion.mpr ⟨f i%3^k,mem_image.mpr ⟨i,I,rfl⟩,
    mem_filter.mpr ⟨X,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ k))⟩⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixLift.sub, #[`Nat.mod_add_div,`Nat.div_lt_iff_lt_mul]),
      (`ForestRadixLift.cap, #[`ForestRadixLift.sub,`Finset.card_image_le]),
      (`ForestRadixLift.complete, #[`ForestRadixLift.sub,`Finset.eq_of_subset_of_card_le]),
      (`ForestRadixLift.cover, #[`Nat.mod_mod_of_dvd,`Finset.mem_biUnion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRadixLift
