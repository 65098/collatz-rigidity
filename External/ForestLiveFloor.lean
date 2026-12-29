import ForestLiveRate

namespace ForestLiveFloor
open ForestLiveRate GuardSourceTower Finset Classical

theorem even (j : ℕ) : StripLaw.portion 0 0 j ≤ 2*mass livePool j := by
  have e : (StripHoles.live 0 j (0+1+j) 0).card ≤ (livePool j).card := by
    apply card_le_card_of_injOn (fun r => 2*r)
    · intro r p
      obtain ⟨m,b⟩ := mem_filter.mp p
      have l : 2*r < 2^(j+1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left (mem_range.mp m) (by decide)
      rw [show 0+1+j=j+1 by omega,zero_add,show (2:ℕ)^(0+1)=2 by decide,Nat.mod_eq_of_lt l] at b
      exact mem_filter.mpr ⟨mem_range.mpr l,b⟩
    intro r _ s _ h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
  unfold StripLaw.portion mass
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem bound (j : ℕ) : 1≤8*(1+(j.sqrt:ℝ))*mass livePool j := by
  have f : StripWidths.front 0 0 (1,2) := Or.inl ⟨rfl,by decide⟩
  have e := StripLaw.exactPortion (h:=0) (x:=0) (by decide) f j
  have t := GuardWalkVolume.low (1,2) j
  rw [← e] at t
  simp only [GuardWalkVolume.curve,Nat.cast_one] at t
  have h := (div_le_iff₀ (by positivity)).mp
    (t.trans (mul_le_mul_of_nonneg_left (even j) (by norm_num : (0:ℝ)≤2)))
  have z : 0≤mass livePool j := by unfold mass; positivity
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.sqrt) z]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLiveFloor.even, #[`Finset.card_le_card_of_injOn, `ForestLiveRate.livePool]),
      (`ForestLiveFloor.bound, #[`ForestLiveFloor.even, `GuardWalkVolume.low, `StripLaw.exactPortion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLiveFloor
