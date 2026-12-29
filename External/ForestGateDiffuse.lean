import ForestGateFiber

namespace ForestGateDiffuse
open StripGateClock FloorVisits ForestLiveRate Filter Finset Classical
noncomputable section

def thick (U : ℕ → Finset ℕ) (j : ℕ) :=
  if 1/((j:ℝ)+1)^2 ≤ scaled U j then U j else ∅

theorem sub (U : ℕ → Finset ℕ) (j : ℕ) : thick U j ⊆ U j := by
  unfold thick
  split <;> simp

theorem iff_sum (U : ℕ → Finset ℕ) : Summable (scaled (thick U)) ↔ Summable (scaled U) := by
  have s : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ (a.add s)
    intro j
    by_cases h : 1/((j:ℝ)+1)^2 ≤ scaled U j
    · have eq : scaled (thick U) j = scaled U j := by unfold scaled; rw [thick, if_pos h]
      rw [eq]
      exact le_add_of_nonneg_right (by positivity)
    exact (le_of_not_ge h).trans (le_add_of_nonneg_left (by unfold scaled; positivity))
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ a
  intro j
  unfold scaled
  gcongr
  exact sub U j

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ (U : ℕ → Finset ℕ), U j ⊆ Good j → ∀ {b : ℕ}, j/20≤b → b≤j/10 →
    ∀ (z : ℕ) (T : Finset ℕ), T ⊆ thick U j → (∀ y∈T, ∃ t, Landing (2^b) y z t) →
    (T.card:ℝ)*2^(span j b) ≤ C*((j:ℝ)+1)^3*(thick U j).card := by
  obtain ⟨C,c,g⟩ := ForestGateFiber.bound
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [g] with j p
  intro U u b l r z T m h
  by_cases e : 1/((j:ℝ)+1)^2 ≤ scaled U j
  · have f := p l r {z} T (m.trans ((sub U j).trans u))
      (fun y a => ⟨z,by simp,h y a⟩)
    rw [card_singleton,Nat.cast_one,mul_one,div_mul_eq_mul_div] at f
    have v : 0 < ((livePool j).card:ℝ) := by
      by_contra! k
      have d := le_antisymm k (Nat.cast_nonneg _)
      simp [scaled,d] at e
      linarith [show (0:ℝ)<1/((j:ℝ)+1)^2 by positivity]
    have a : ((livePool j).card:ℝ) ≤ (thick U j).card*((j:ℝ)+1)^2 := by
      rw [thick,if_pos e]
      unfold scaled at e
      have w := e.trans (div_le_self (by positivity) (by simp))
      rwa [div_le_div_iff₀ (by positivity) v,one_mul] at w
    calc
      _ ≤ C*(6*j+1)*(livePool j).card := (div_le_iff₀ v).mp f
      _ ≤ C*(6*((j:ℝ)+1))*((thick U j).card*((j:ℝ)+1)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) c) a (by positivity) (by positivity)
      _ = _ := by ring
  rw [thick, if_neg e] at m ⊢
  have t : T = ∅ := by simpa using m
  simp [t]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateDiffuse.sub, #[`ForestGateDiffuse.thick]),
      (`ForestGateDiffuse.iff_sum, #[`ForestGateDiffuse.sub, `Real.summable_one_div_nat_pow]),
      (`ForestGateDiffuse.bound, #[`ForestGateFiber.bound, `ForestGateDiffuse.sub])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end
end ForestGateDiffuse
