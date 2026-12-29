-- Lean 4.30.0-rc2. A uniform bound for unweighted actual visits on either side.
import ForestLowMass
import ForestSparseMass
namespace GuardMassVisits
open GuardMissEnergy GuardMissPair GuardMissBulk GuardTwinEnergy GuardBloomCost GuardSourceTower
open ForestMenuResidual StripHarmonic StripStopping Finset Classical
noncomputable section
variable (P : Family) (H : ℕ) (V : Selection)
def count (i x : ℕ) := (prior P i x \ V i x).card
def volume (i x : ℕ) := outgoing P H V i x * fee i x
def few (q : ℕ) := pick P (fun i x => count P V i x ≤ q^2 ∨ volume P H V i x ≤ (q:ℝ)^2)
def tall (q : ℕ) (j : ℕ) := (P j).filter fun y => q<StripWidths.gap j y
theorem part {i x q : ℕ} (s : P i ⊆ DepthPool.pool i)
    (m : x∈few P H V q i) :
    x∈StripVolume.low q i ∪ weak (tall P q) H V q i := by
  obtain ⟨p,a⟩ := picked P m
  by_cases l : StripWidths.gap i x ≤ q
  · exact mem_union_left _ (mem_filter.mpr ⟨s p,l⟩)
  have u : ∀ j, tall P q j ⊆ P j := fun _ => filter_subset _ _
  have r : x∈tall P q i := mem_filter.mpr ⟨p,lt_of_not_ge l⟩
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨r,?_⟩
  change min _ _ ≤ (q:ℝ)
  have e {k y} (h : y∈tall P q k) : (q:ℝ)+1 ≤ fee k y := by
    have : (q:ℝ) ≤ StripWidths.gap k y := by exact_mod_cast (mem_filter.mp h).2.le
    unfold fee;linarith
  rcases a with a|a
  · apply min_le_of_left_le
    let T := prior (tall P q) i x \ V i x
    have b : T ⊆ prior P i x \ V i x := by
      intro j g
      obtain ⟨z,n⟩ := mem_sdiff.mp g
      obtain ⟨c,d,f⟩ := mem_filter.mp z
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨c,d,u j f⟩,n⟩
    apply (sum_le_card_nsmul T _ (1/((q:ℝ)+1)) (fun j t =>
      one_div_le_one_div_of_le (by positivity) (e (mem_filter.mp (mem_sdiff.mp t).1).2.2))).trans
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have h : (T.card:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast (card_le_card b).trans a
    nlinarith
  apply min_le_of_right_le
  apply le_of_mul_le_mul_right _ (show 0<fee i x by unfold fee;positivity)
  apply le_trans _ (a.trans (by nlinarith [e r]))
  apply mul_le_mul_of_nonneg_right _ (by unfold fee;positivity)
  apply div_le_div_of_nonneg_right _ (by unfold fee;positivity)
  apply sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y t
  obtain ⟨w,b⟩ := mem_filter.mp t
  obtain ⟨g,f⟩ := mem_filter.mp w
  obtain ⟨z,n⟩ := mem_sdiff.mp b
  obtain ⟨c,d,h⟩ := mem_filter.mp z
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨u j g,f⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨c,d,u _ h⟩,n⟩⟩
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z
theorem cap : ∃ L : ℝ, 0≤L ∧ ∀ P : Family, (∀ j, P j ⊆ Q j) →
    ∀ H V, valid K A C Z H V → ∀ q : ℕ, total (few P H V q) H ≤ L*((q:ℝ)+1) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨B,b,h⟩ := GuardMissInduced.cap K A C Z D
  obtain ⟨E,e,t⟩ := ForestLowMass.cap
  have d := positive D
  refine ⟨E+8*capital D*(1+B),by positivity,fun P s H V a q => ?_⟩
  have z := h H V a (tall P q)
    (fun j => (filter_subset _ _).trans ((s j).trans (ForestCombined.sub K A C Z j)))
    q (by positivity)
  apply le_trans _ ((add_le_add (t q H) z).trans ?_)
  · unfold total
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold mass
    rw [← add_div,← Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    exact card_le_card fun x m => part P H V
      (fun y u => (ForestCombined.clean K A C Z j y (s j u)).1) m
  · rw [add_mul,mul_assoc (8*capital D) (1+B)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
#print axioms part
#print axioms cap
end
end GuardMassVisits
