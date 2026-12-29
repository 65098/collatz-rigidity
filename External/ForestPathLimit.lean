import ForestPathResult

namespace ForestPathLimit
open ForestGateFamily ForestOddTight Finset ForestPathImage

theorem possible {n : ℕ} (h:2^128≤n) : ForestPathResult.Budget n := by
  have sc := (scale h).1
  have e : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
  unfold ForestPathResult.Budget
  intro a
  have pos : 5≤a := by unfold a gate IslandPortRatioRelayTop.top;omega
  let t := 2^(a-4)
  have eq : 2^a=t*16 := by
    change 2^a=2^(a-4)*2^4
    rw [←pow_add,Nat.sub_add_cancel (by omega : 4≤a)]
  let f := fun k : ℕ => 3*(3*t+k)+1
  let C := (range t).image f
  have one : 1∈residues 1 0 := by
    exact mem_image.mpr ⟨0,by decide,by decide⟩
  have proper (b) (I:b∈C) : 2^a<2*b ∧ b≤2^a ∧ b%3^(0+1)∈residues 1 0 := by
    obtain ⟨k,K,rfl⟩ := mem_image.mp I
    have := mem_range.mp K
    unfold f
    refine ⟨by omega,by omega,?_⟩
    rw [show (3*(3*t+k)+1)%3^(0+1)=1 by omega]
    exact one
  refine ⟨1,by omega,by decide,0,by decide,ForestPathCount.count (by decide),C,?_,
    ForestPathInterval.bound (by omega) (by decide) proper,proper⟩
  have inj : Set.InjOn f (range t) := by
    intro i _ j _ E
    unfold f at E
    omega
  unfold C
  rw [card_image_of_injOn inj,card_range]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathLimit.possible, #[`ForestPathCount.count,`ForestPathInterval.bound,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathLimit
