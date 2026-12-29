import ForestTriTwinHit

namespace ForestTriShared
open Clock24 CrossScale

def change (X : ℕ→ℕ) (q j t v : ℕ) :=
  ∃ i≤t,0<odds (X q) i ∧ odds (run (X q) i) (t-i)=j ∧
    run (X v) i%2^(t-i)≠run (X q) i%2^(t-i)

theorem shared {S V : Finset ℕ} {f X : ℕ→ℕ} {q j z t p : ℕ}
    (Q : q∈S) (D : S⊆V) (H : ForestTriTreeWeight.full (S.image f) j (f q))
    (A : ∀ w∈V,run (X w) t=f w+z ∧ odds (X w) t=p) (L : j<p) :
    ∃ w∈S,ForestTriTwinHit.alt f q j w ∧
      ∀ v∈V,f v%3^(j+1)=f w%3^(j+1) → change X q j t v := by
  obtain ⟨i,I,O,J⟩ := ForestTriLength.cut (L.trans_eq (A q (D Q)).2.symm)
  obtain ⟨w,W,E,U,N,_⟩ := ForestTriEscape.escape Q H (fun b B => A b (D B)) i I O J
  refine ⟨w,W,⟨U,N⟩,?_⟩
  intro v B F
  refine ⟨i,I,O,J,?_⟩
  intro g
  have a := (ForestMixedPrefix.prefix g (t-i) le_rfl).1.trans J
  have l := ChargeLanding.splitOdds (X v) i (t-i)
  have r := ChargeLanding.splitOdds (X q) i (t-i)
  rw [Nat.add_sub_of_le I,(A v B).2,a] at l
  rw [Nat.add_sub_of_le I,(A q (D Q)).2,J] at r
  have m := ForestTriUnit.avoid (A v B).1 I (by omega) a
  rw [g] at m
  exact m (((show Nat.ModEq (3^(j+1)) (f v) (f w) from F).add_right z).trans E)

open Lean in
run_cmd do
  let n := `ForestTriShared.shared
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTriLength.cut,`ForestTriEscape.escape,`ForestMixedPrefix.prefix,
      `ChargeLanding.splitOdds,`ForestTriUnit.avoid] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriShared
