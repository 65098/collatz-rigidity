import ForestGateFiber

namespace ForestGateTrim
open StripGateClock GateTest FloorVisits ForestLiveRate Filter Finset Classical
noncomputable section

def slice (Z : ℕ → ℕ → Finset ℕ) (j b : ℕ) :=
  (Good j).filter fun y => ∃ z∈Z j b, ∃ t, Landing (2^b) y z t

def removed (Z : ℕ → ℕ → Finset ℕ) (j : ℕ) :=
  (Icc (j/20) (j/10)).biUnion (slice Z j)

def rest (Z : ℕ → ℕ → Finset ℕ) (j : ℕ) := Good j \ removed Z j

def Small (Z : ℕ → ℕ → Finset ℕ) :=
  ∀ᶠ j : ℕ in atTop, ∀ b, j/20≤b → b≤j/10 → (j+1)^4 * (Z j b).card ≤ 2^(span j b)

theorem paid {Z : ℕ → ℕ → Finset ℕ} (s : Small Z) : Summable (scaled (removed Z)) := by
  obtain ⟨C,c,h⟩ := ForestGateFiber.bound
  obtain ⟨N,f⟩ := eventually_atTop.mp (h.and s)
  have sum : Summable (fun j : ℕ => 6*C*(1/((j:ℝ)+1)^2)) := by
    simpa using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))).mul_left (6*C)
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _
    ((summable_nat_add_iff N).mpr sum)
  intro n
  let j := n+N
  obtain ⟨p,q⟩ := f j (by unfold j; omega)
  let T := Icc (j/20) (j/10)
  have row (b : ℕ) (a : b∈T) :
      ((slice Z j b).card:ℝ)/(livePool j).card ≤ 6*C/((j:ℝ)+1)^3 := by
    obtain ⟨l,u⟩ := mem_Icc.mp a
    have g := p l u (Z j b) (slice Z j b) (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
    have z : ((j:ℝ)+1)^4 * (Z j b).card ≤ (2:ℝ)^(span j b) := by exact_mod_cast q b l u
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^(span j b))
    calc
      _ = ((slice Z j b).card/(livePool j).card * (2:ℝ)^(span j b))*((j:ℝ)+1)^3 := by ring
      _ ≤ C*(6*((j:ℝ)+1))*(Z j b).card*((j:ℝ)+1)^3 := by
        apply mul_le_mul_of_nonneg_right (g.trans _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) c) (by positivity)
      _ = 6*C*(((j:ℝ)+1)^4 * (Z j b).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left z (by positivity)
  have t : (T.card:ℝ) ≤ (j:ℝ)+1 := by
    have a : T ⊆ range (j+1) := fun i m => mem_range.mpr (by have := (mem_Icc.mp m).2; omega)
    exact_mod_cast (card_le_card a).trans (card_range _).le
  have v : ((removed Z j).card:ℝ) ≤ ∑ b∈T, ((slice Z j b).card:ℝ) := by
    exact_mod_cast (show (removed Z j).card ≤ ∑ b∈T, (slice Z j b).card from card_biUnion_le)
  change scaled (removed Z) j ≤ 6*C*(1/((j:ℝ)+1)^2)
  unfold scaled
  apply (div_le_self (by positivity) (by simp)).trans
  apply (div_le_div_of_nonneg_right v (by positivity)).trans
  rw [Finset.sum_div]
  apply (sum_le_card_nsmul _ _ _ row).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq
  field_simp

theorem criterion {Z : ℕ → ℕ → Finset ℕ} (s : Small Z) :
    (∀ x, 0<x → Converges x) ↔ Summable (scaled (rest Z)) := by
  rw [StripGateClock.criterion]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ h
    intro j
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)) (by positivity)
  intro h
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled; positivity) _ (h.add (paid s))
  intro j
  have a : Good j ⊆ rest Z j ∪ removed Z j := by
    intro x hx
    by_cases r : x ∈ removed Z j
    · exact mem_union_right _ r
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,r⟩)
  simp only [scaled,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card a).trans (card_union_le _ _))) (by positivity)) (by positivity)

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateTrim.paid, #[`ForestGateFiber.bound, `Real.summable_one_div_nat_pow]),
      (`ForestGateTrim.criterion, #[`ForestGateTrim.paid, `StripGateClock.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateTrim
