import ForestRadixResult

namespace ForestMixedMass
open Finset ForestRadixWeight

def block (A : Finset ℕ) (f : ℕ → ℕ) (r d : ℕ) := A.filter fun i => f i%2^r=d

def penalty (A : Finset ℕ) (f : ℕ → ℕ) (r k i : ℕ) :=
  misses (block A f r (f i%2^r)) f k (f i%3^k)

theorem mass (A : Finset ℕ) (f : ℕ → ℕ) (r k : ℕ)
    (inj : Set.InjOn (fun i => f i%(2^r*3^k)) A) :
    (∑ i∈A,cost k (penalty A f r k i)) ≤ 2^r*(2^k*3^k) := by
  have cover : ∀ i∈A,f i%2^r∈range (2^r) := fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [←sum_fiberwise_of_maps_to (g:=fun i => f i%2^r) cover]
  apply (sum_le_card_nsmul _ _ (2^k*3^k) ?_).trans (by simp)
  intro d _
  have unique : Set.InjOn (fun i => f i%3^k) (block A f r d) := by
    intro i I j J e
    obtain ⟨u,p⟩ := mem_filter.mp I
    obtain ⟨v,q⟩ := mem_filter.mp J
    exact inj u v ((Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow r k (by decide : Nat.Coprime 2 3))).mp ⟨p.trans q.symm,e⟩)
  have bound := ForestRadixWeight.mass (block A f r d) f k
  unfold ForestRadixLift.levels at bound
  rw [sum_image unique] at bound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro i I
  unfold penalty
  rw [(mem_filter.mp I).2]

open Lean in
run_cmd do
  let n := `ForestMixedMass.mass
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestRadixWeight.mass,`Nat.modEq_and_modEq_iff_modEq_mul,
      `Finset.sum_fiberwise_of_maps_to,`Finset.sum_image] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestMixedMass
