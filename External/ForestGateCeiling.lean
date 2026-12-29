import IslandPortGateNormal

namespace ForestGateCeiling
open IslandPortGateNormal ForestGateFamily CrossScale Finset

theorem bound {n : ℕ} (a : 20≤n) {T : Finset ℕ}
    (good : ∀ z∈T, normal n z ∧ z≤2^height n)
    (inj : ∀ z∈T, ∀ y∈T, run z (extra n)=run y (extra n) → z=y) :
    T.card ≤ 2^upper n := by
  rw [← card_range (2^upper n)]
  exact card_le_card_of_injOn (fun z => run z (extra n))
    (fun z h => mem_range.mpr (short a (good z h).1 (good z h).2))
    (fun z h y m => inj z h y m)

theorem groups {n R : ℕ} (a : 20≤n) {T : ℕ → Finset ℕ}
    (size : ∀ i<R, (T i).card=n+1)
    (good : ∀ i<R, ∀ z∈T i, normal n z ∧ z≤2^height n)
    (inj : ∀ i<R, ∀ z∈T i, ∀ j<R, ∀ y∈T j,
      run z (extra n)=run y (extra n) → i=j ∧ z=y) :
    R*(n+1) ≤ 2^upper n := by
  have eq : ((range R).sigma T).card=R*(n+1) := by
    rw [card_sigma,sum_congr rfl (fun i h => size i (mem_range.mp h)),sum_const,
      smul_eq_mul,card_range]
  rw [← eq,← card_range (2^upper n)]
  apply card_le_card_of_injOn (fun p => run p.2 (extra n))
  · intro p h
    obtain ⟨l,b⟩ := mem_sigma.mp h
    obtain ⟨u,v⟩ := good p.1 (mem_range.mp l) p.2 b
    exact mem_range.mpr (short a u v)
  rintro ⟨i,z⟩ h ⟨j,y⟩ m e
  obtain ⟨l,b⟩ := mem_sigma.mp h
  obtain ⟨k,c⟩ := mem_sigma.mp m
  have q : i=j ∧ z=y := inj i (mem_range.mp l) z b j (mem_range.mp k) y c e
  obtain ⟨rfl,rfl⟩ := q
  rfl

open Lean in
run_cmd do
  for n in #[`ForestGateCeiling.bound, `ForestGateCeiling.groups] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in #[`IslandPortGateNormal.short, `Finset.card_le_card_of_injOn] do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateCeiling
