import ForestPathLift

namespace ForestPathMany
open FloorVisits Clock24 CrossScale Finset

theorem many {a : ℕ} (A : 6≤a) :
    ∃ C : Finset ℕ,C.card=2^(a-4) ∧ ∀ b∈C,∃ x,Landing (2^a) x b 4 ∧
      Landing (2^a) (x+1) b 4 ∧ odds x 4=1 ∧ odds (x+1) 4=1 ∧
      run x 3=run (x+1) 3 ∧ ∀ s<3,run x s≠run (x+1) s := by
  let t := 2^(a-4)
  have p : 4≤t := Nat.pow_le_pow_right (n:=2) (i:=2) (by decide) (by omega)
  have e : 2^a=t*16 := by
    unfold t
    rw [show (16:ℕ)=2^4 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  let f := fun s => 7+3*(4*t+s)
  refine ⟨(range t).image f,?_,?_⟩
  · have inj : Set.InjOn f (range t) := by
      intro i _ j _ eq
      unfold f at eq
      omega
    rw [card_image_of_injOn inj,card_range]
  intro b B
  obtain ⟨s,I,rfl⟩ := mem_image.mp B
  have l := mem_range.mp I
  let k := 4*t+s
  refine ⟨36+16*k,?_⟩
  rw [show 36+16*k+1=37+16*k by omega]
  exact ForestPathLift.lift (a:=a) (k:=k) (by unfold k;omega) (by unfold k;omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathMany.many, #[`ForestPathLift.lift,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathMany
