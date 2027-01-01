import Q1SyncWindow

/-! Single source-side mask, suitable for low-code estimates with a real bias q>1/2. -/
noncomputable section
namespace Q1Sync
open RankAudit RankAudit.Clock Finset Filter Topology
open scoped Classical

def mask (t : ℕ) :=
  badAdd t ∪ (badDiv t).image (fun z => (3*z)%2^t)

theorem mask_card (t : ℕ) :
    (mask t).card ≤ (badAdd t).card + (badDiv t).card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem mask_zero :
    Tendsto (fun t => proportion t (mask t)) atTop (𝓝 0) := by
  have e := badAdd_limit.add badDiv_limit
  rw [zero_add] at e
  apply squeeze_zero (fun _ => by unfold proportion; positivity) _ e
  intro t
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast mask_card t) (by positivity)

theorem mem_mask_div {x t : ℕ} (d : 3 ∣ x) (p : (x/3)%2^t ∈ badDiv t) :
    x%2^t ∈ mask t := by
  apply mem_union_right
  exact mem_image.mpr ⟨_,p,by rw [Nat.mul_mod_mod,Nat.mul_div_cancel' d]⟩

/-- Approaching the fair bias from the right at a fixed, already chosen t. -/
theorem choose_bias {E : ℕ → Finset ℕ}
    (lim : Tendsto (fun t => proportion t (E t)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) (l : ℕ) :
    ∃ t ≥ l, ∃ q : ℝ, 1/2 < q ∧ q ≤ 3/4 ∧ 4 * (E t).card * q^t < ε := by
  obtain ⟨t,tl,ht⟩ := ((eventually_ge_atTop l).and
    (lim.eventually_lt_const (show (0:ℝ) < ε/4 by positivity))).exists
  have p : 4 * ((E t).card:ℝ) * (1/2:ℝ)^t < ε := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,mul_div_assoc]
    unfold proportion at ht
    linarith
  have ct : ContinuousAt (fun q : ℝ => 4 * ((E t).card:ℝ) * q^t) (1/2:ℝ) :=
    continuousAt_const.mul (continuousAt_id.pow _)
  have w : ∀ᶠ q : ℝ in 𝓝[>] (1/2:ℝ), 4 * (E t).card * q^t < ε :=
    (ct.eventually (gt_mem_nhds p)).filter_mono nhdsWithin_le_nhds
  have v : ∀ᶠ q : ℝ in 𝓝[>] (1/2:ℝ), q < 3/4 :=
    (eventually_lt_nhds (by norm_num : (1/2:ℝ) < 3/4)).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ q : ℝ in 𝓝[>] (1/2:ℝ), 1/2 < q := self_mem_nhdsWithin
  obtain ⟨q,hq,a,b⟩ := (u.and (v.and w)).exists
  exact ⟨t,tl,q,hq,a.le,b⟩

theorem mask_bias (ε : ℝ) (he : 0 < ε) (l : ℕ) :
    ∃ t ≥ l, ∃ q : ℝ, 1/2 < q ∧ q ≤ 3/4 ∧ 4 * (mask t).card * q^t < ε :=
  choose_bias mask_zero ε he l

def marked (P : Finset ℕ) (t : ℕ) (T : Finset ℕ) := T.filter fun x => x%2^t ∈ P

theorem common_bound (y X b d t : ℕ) (hy : y%2=1) :
    let T := tree y X b d
    (breaks T).card + (holes T).card ≤ 2*(early T y t).card + (cap T X).card +
      (top T y d).card + 2*(marked (mask t) t (high T y t)).card := by
  let T := tree y X b d
  have a : addLoss T y t t ⊆ marked (mask t) t (high T y t) := by
    intro x hx
    obtain ⟨m,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,mem_union_left _ p⟩
  have j : divLoss T y t t ⊆ marked (mask t) t (high T y t) := by
    intro x hx
    obtain ⟨m,dv,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,mem_mask_div dv p⟩
  have p := budget y X b d t t hy le_rfl
  have u := card_le_card a
  have v := card_le_card j
  change (breaks T).card + (holes T).card ≤ charge T y X d t t at p
  unfold charge at p
  dsimp only
  unfold T at *
  omega

#print axioms mask_zero
#print axioms choose_bias
#print axioms mask_bias
#print axioms common_bound
end Q1Sync
