import ForestRadixUnits

namespace ForestRadixRealize
open Finset CrossScale Clock24 ForestRadixUnits

theorem injective (x t k : ℕ) :
    Set.InjOn (fun d => (x+2^t*d)%3^k) (range (3^k)) := by
  intro i I j J h
  have c : Nat.Coprime (3^k) (2^t) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have e : i%3^k=j%3^k := Nat.ModEq.cancel_left_of_coprime c
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) h)
  rwa [Nat.mod_eq_of_lt (mem_range.mp I),Nat.mod_eq_of_lt (mem_range.mp J)] at e

theorem realize (x t k : ℕ) {r : ℕ} (h : r<3^k) :
    ∃ d<3^k, (x+2^t*d)%3^k=r ∧ odds (x+2^t*d) t=odds x t ∧
      run (x+2^t*d) t=run x t+3^odds x t*d := by
  have e : (range (3^k)).image (fun d => (x+2^t*d)%3^k) = range (3^k) := by
    apply eq_of_subset_of_card_le
    · intro y Y
      obtain ⟨d,_,rfl⟩ := mem_image.mp Y
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_image_of_injOn (injective x t k)]
  obtain ⟨d,D,u⟩ := mem_image.mp (e.symm ▸ mem_range.mpr h :
    r∈(range (3^k)).image (fun d => (x+2^t*d)%3^k))
  exact ⟨d,mem_range.mp D,u,DeepFork.shadow x d t⟩

-- Only the residue of the endpoint is fixed.
def offsets (x t k : ℕ) :=
  (range (3^(k+1))).filter fun d => (x+2^t*d)%3≠0

theorem cover (x t k : ℕ) :
    (offsets x t k).image (fun d => (x+2^t*d)%3^(k+1)) = units k := by
  have p : 3 ∣ 3^(k+1) := by rw [pow_succ]; exact dvd_mul_left _ _
  ext r
  constructor
  · intro h
    obtain ⟨d,D,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),by
      rw [Nat.mod_mod_of_dvd _ p]; exact (mem_filter.mp D).2⟩
  intro h
  obtain ⟨v,u⟩ := mem_filter.mp h
  obtain ⟨d,D,e,_⟩ := realize x t (k+1) (mem_range.mp v)
  rw [←e,Nat.mod_mod_of_dvd _ p] at u
  exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr D,u⟩,e⟩

theorem count (x t k q : ℕ) (e : odds x t=q) :
    (offsets x t k).card=2*3^k ∧
    ((offsets x t k).image fun d => (x+2^t*d)%3^(k+1)).card=2*3^k ∧
    ∀ d∈offsets x t k, (x+2^t*d)%3≠0 ∧ odds (x+2^t*d) t=q ∧
      run (x+2^t*d) t%3^q=run x t%3^q := by
  have z := cover x t k
  have c : (units k).card=2*3^k := ForestRadixUnits.count k
  rw [z]
  refine ⟨?_,c,?_⟩
  · have inj := (injective x t (k+1)).mono (show (offsets x t k : Set ℕ) ⊆ ↑(range (3^(k+1))) from
      fun _ D => (mem_filter.mp D).1)
    rw [←card_image_of_injOn inj,z,c]
  intro d D
  obtain ⟨a,b⟩ := DeepFork.shadow x d t
  exact ⟨(mem_filter.mp D).2,a.trans e,by rw [b,e,Nat.add_mul_mod_self_left]⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixRealize.injective, #[`Nat.ModEq.cancel_left_of_coprime]),
      (`ForestRadixRealize.realize, #[`ForestRadixRealize.injective,`DeepFork.shadow]),
      (`ForestRadixRealize.cover, #[`ForestRadixRealize.realize,`Nat.mod_mod_of_dvd]),
      (`ForestRadixRealize.count, #[`ForestRadixRealize.cover,`ForestRadixUnits.count,`DeepFork.shadow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRadixRealize
