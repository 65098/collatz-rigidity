-- Lean 4.30.0-rc2. Simultaneously impose separation, actual neighbors and a schedule.
import ForestFanAverage
import GuardLinkPacked
namespace GuardLinkMean
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkBinCost IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

def nearby (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ) (v : ℕ) :=
  R.filter fun w => src (D v)≤src (D w) ∧
    src (D w)≤src (D v)+GuardLinkLocalBins.span n (F.h r) (F.h k)
def price (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ)
    (b : ℕ) (f : ℕ → ℕ → ℕ) (v : ℕ) :=
  min (nearby F r k D R v).card (min (GuardLinkPacked.fee F r k (src (D v)) (f v)) b)
theorem improves (b v : ℕ) (f : ℕ → ℕ → ℕ) :
    price F r k D R b f v≤ForestFanAverage.weight F r k b (D v) :=
  (min_le_right _ _).trans (min_le_min (GuardLinkPacked.le ..) le_rfl)
theorem averageOn {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {b : ℕ}
    (f0 : ℕ → ℕ → ℕ) (fc : ∀ v∈R, GuardLinkPacked.cluster n (F.h k) (f0 v))
    (sched : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      Schedule D i (F.h k) W (F.h r) b) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*price F r k D R b f0 v-1) := by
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
  let f := fun v => price F r k D R b f0 v
  have t := ForestIncidence.bound R (used R D) A f s
  have u : (∑ v∈R,(A v).card)^2 ≤ (used R D).card * (∑ v∈R,(A v).card*(2*f v-1)) := by
    apply t
    intro y _ W m p e
    have g := fun v q => h v (m q)
    have own (v) (q : v∈W) : ∃ i∈(D v).S, low (D v) i=y := by
      obtain ⟨i,r,z⟩ := mem_image.mp (sub v (m q) (e v q))
      exact ⟨i,(mem_erase.mp r).2,z⟩
    obtain ⟨w,q,t,c⟩ := GuardLinkPacked.pack a l d g own p
    choose! i hr using own
    have subW : W⊆nearby F r k D R w :=
      fun v u => mem_filter.mpr ⟨m u,t v u⟩
    exact ⟨w,q,le_min (card_le_card subW) (le_min (c _ (fc w (m q)))
      (IslandPortRatioMulti.bound a l g hr (sched W m i y hr)))⟩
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

theorem average (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) {b : ℕ}
    (f0 : ℕ → ℕ → ℕ) (fc : ∀ v∈R, GuardLinkPacked.cluster n (F.h k) (f0 v))
    (sched : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      Schedule D i (F.h k) W (F.h r) b) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*price F r k D R b f0 v-1) :=
  averageOn a l d h f0 fc sched

theorem plain (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R,
      (2*price F r k D R (IslandPortRatioLevels.fee n (F.h r) (F.h k))
        (fun _ i => (i+0)/2) v-1) :=
  average a l d h _ (fun _ _ => GuardLinkPacked.halves _ _ _) (fun _ _ _ _ _ => Schedule.last)
#print axioms improves
#print axioms plain
end
end GuardLinkMean
