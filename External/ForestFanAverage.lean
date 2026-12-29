import ForestIncidence
import IslandPortRatioMulti
namespace ForestFanAverage
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkBinCost IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

def weight (F : Data n) (r k : Fin (n+1)) (b : ℕ) (P : Port n) :=
  min (GuardLinkBinCost.fee F r k (src P)) b

theorem capOn {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {b : ℕ}
    (cap : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      W.card ≤ b) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*weight F r k b (D v)-1) := by
  let T := fun v => ((D v).S.erase (D v).i).image (low (D v))
  have pick (v) (p : v∈R) : ∃ A⊆T v, A.card=N n-1 := by
    apply le_card_iff_exists_subset_card.mp
    have g := h v p
    have m := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
    unfold T low
    rw [card_image_of_injOn (m.mono (coe_subset.mpr (erase_subset _ _))),card_erase_of_mem g.2.1]
    exact Nat.sub_le_sub_right g.1.1.1.2.2 _
  choose! A sub size using pick
  have s : ∀ v∈R, A v ⊆ used R D := fun v p x u => mem_biUnion.mpr ⟨v,p,sub v p u⟩
  let f := fun v => weight F r k b (D v)
  have t := ForestIncidence.bound R (used R D) A f s
  have u : (∑ v∈R,(A v).card)^2 ≤ (used R D).card * (∑ v∈R,(A v).card*(2*f v-1)) := by
    apply t
    intro y _ W m p e
    have g := fun v q => h v (m q)
    have own (v) (q : v∈W) : ∃ i∈(D v).S, low (D v) i=y := by
      obtain ⟨i,r,z⟩ := mem_image.mp (sub v (m q) (e v q))
      exact ⟨i,(mem_erase.mp r).2,z⟩
    obtain ⟨w,q,c⟩ := GuardLinkLocalBins.localize a l d g own p
    choose! i r using own
    exact ⟨w,q,le_min c (cap W m i y r)⟩
  have e : ∑ v∈R,(A v).card=R.card*(N n-1) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl size
  have m : ∑ v∈R,(A v).card*(2*f v-1) = (N n-1)*∑ v∈R,(2*f v-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun v p => by rw [size v p]
  rw [e,m,mul_pow,pow_two (N n-1)] at u
  by_cases z0 : N n-1=0
  · simp [z0]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z0)
  change (N n-1)*(R.card^2*(N n-1)) ≤ (N n-1)*((used R D).card*∑ v∈R,(2*f v-1))
  convert u using 1 <;> ring

theorem averageOn {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {b : ℕ}
    (sched : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      Schedule D i (F.h k) W (F.h r) b) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*weight F r k b (D v)-1) := by
  apply capOn a l d h
  intro W m i y r
  exact IslandPortRatioMulti.bound a l (fun v p => h v (m p)) r (sched W m i y r)

theorem average (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) {b : ℕ}
    (sched : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      Schedule D i (F.h k) W (F.h r) b) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*weight F r k b (D v)-1) :=
  averageOn a l d h sched

theorem last (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R,
      (2*weight F r k (IslandPortRatioLevels.fee n (F.h r) (F.h k)) (D v)-1) :=
  average a l d h (fun _ _ _ _ _ => Schedule.last)

end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestFanAverage.average, #[`ForestFanAverage.averageOn]),
      (`ForestFanAverage.averageOn, #[`ForestFanAverage.capOn, `IslandPortRatioMulti.bound]),
      (`ForestFanAverage.capOn, #[`ForestIncidence.bound, `GuardLinkLocalBins.localize,
        `ForestCoreSync.matching]),
      (`ForestFanAverage.last, #[`ForestFanAverage.average, `IslandPortRatioLevels.Schedule.last])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFanAverage
