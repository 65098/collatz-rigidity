import Q1Endpoint

/-! Source-weighted rank estimates. All weights count rows in the ORIGINAL tree.
Zero-size trees have zero weight. No independence assumptions on the targets. -/
noncomputable section
open Finset Filter Topology
namespace RankAudit
open scoped Classical

structure Window where
  targets : Finset ℕ
  rows : ℕ → Finset ℕ

namespace Window
def n (w : Window) (y : ℕ) : ℝ := (w.rows y).card
def mass (w : Window) : ℝ := ∑ y ∈ w.targets, w.n y
def cost (w : Window) (f : ℕ → ℝ) : ℝ := (∑ y ∈ w.targets, f y) / w.mass
def err (w : Window) (f : ℕ → ℝ) : ℝ := w.cost fun y => w.n y * |f y|
def tail (w : Window) (f : ℕ → ℝ) (e : ℝ) : ℝ :=
  w.cost fun y => if e ≤ |f y| then w.n y else 0
def r (w : Window) (y : ℕ) : ℝ := mRank (w.rows y) / w.n y
def c (w : Window) (y : ℕ) : ℝ := (cores (w.rows y)).card / w.n y
def a (w : Window) (y : ℕ) : ℝ := (steps (w.rows y)).card / w.n y
def zeroCost (w : Window) : ℝ := w.targets.card / w.mass
def smoothCost (w : Window) (P : ℕ) : ℝ := w.cost fun y => (smooth P (w.rows y)).card
def breakCost (w : Window) : ℝ := w.cost fun y => (breaks (w.rows y)).card
def holeCost (w : Window) : ℝ := w.cost fun y => (holes (w.rows y)).card

def Good (w : Window) (P : ℕ) : Prop :=
  0 < w.mass ∧ ∀ y ∈ w.targets, Pos (w.rows y) ∧ Sep P (w.rows y)

theorem n_nonneg (w : Window) (y : ℕ) : 0 ≤ w.n y := by unfold n; positivity
theorem mass_nonneg (w : Window) : 0 ≤ w.mass := sum_nonneg fun y _ => w.n_nonneg y
theorem cost_nonneg {w : Window} {f : ℕ → ℝ} (h : ∀ y ∈ w.targets, 0 ≤ f y) :
    0 ≤ w.cost f := div_nonneg (sum_nonneg h) w.mass_nonneg
theorem cost_mono {w : Window} {f g : ℕ → ℝ} (h : ∀ y ∈ w.targets, f y ≤ g y) :
    w.cost f ≤ w.cost g :=
  div_le_div_of_nonneg_right (sum_le_sum h) w.mass_nonneg
theorem cost_add (w : Window) (f g : ℕ → ℝ) :
    w.cost (fun y => f y + g y) = w.cost f + w.cost g := by
  simp only [cost, sum_add_distrib, add_div]
theorem cost_one (w : Window) : w.cost (fun _ => 1) = w.zeroCost := by
  simp [cost,zeroCost]
theorem err_nonneg (w : Window) (f : ℕ → ℝ) : 0 ≤ w.err f :=
  cost_nonneg fun y _ => mul_nonneg (w.n_nonneg y) (abs_nonneg _)

theorem markov (w : Window) (f : ℕ → ℝ) {e : ℝ} (he : 0 < e) :
    w.tail f e ≤ w.err f / e := by
  rw [le_div_iff₀ he]
  unfold tail err cost
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) w.mass_nonneg
  intro y _
  split
  · exact mul_le_mul_of_nonneg_left ‹_› (w.n_nonneg y)
  · rw [zero_mul]
    exact mul_nonneg (w.n_nonneg y) (abs_nonneg _)

theorem rank_core (w : Window) (P : ℕ) (h : w.Good P) :
    w.err (fun y => w.r y - w.c y) ≤ w.smoothCost P + w.zeroCost := by
  unfold err smoothCost
  rw [← cost_one, ← cost_add]
  apply cost_mono
  intro y hy
  obtain ⟨pos,sep⟩ := h.2 y hy
  obtain ⟨low,up⟩ := rankSandwich (w.rows y) P pos sep
  have L : ((cores (w.rows y)).card : ℝ) ≤ mRank (w.rows y) + ((smooth P (w.rows y)).card : ℝ) := by
    exact_mod_cast low
  have U : (mRank (w.rows y) : ℝ) ≤ ((cores (w.rows y)).card : ℝ)+1 := by exact_mod_cast up
  by_cases q : w.n y = 0
  · rw [q, zero_mul]
    positivity
  unfold r c
  conv_lhs => lhs; rw [← abs_of_nonneg (w.n_nonneg y)]
  rw [← abs_mul]
  rw [mul_sub, mul_div_cancel₀ _ q, mul_div_cancel₀ _ q]
  have : 0 ≤ ((smooth P (w.rows y)).card : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem core_thirds (w : Window) (h : ∀ y ∈ w.targets, Pos (w.rows y)) :
    w.err (fun y => w.c y - 2/3) ≤ w.breakCost + w.holeCost := by
  unfold err breakCost holeCost
  rw [← cost_add]
  apply cost_mono
  intro y hy
  by_cases q : w.n y = 0
  · rw [q, zero_mul]
    positivity
  unfold c
  conv_lhs => lhs; rw [← abs_of_nonneg (w.n_nonneg y)]
  rw [← abs_mul]
  rw [mul_sub, mul_div_cancel₀ _ q, mul_comm (w.n y)]
  exact core_error (w.rows y) (h y hy)

theorem triangle (w : Window) (f g h : ℕ → ℝ) :
    w.err (fun y => f y - h y) ≤
    w.err (fun y => f y - g y) + w.err (fun y => g y - h y) := by
  unfold err
  rw [← cost_add]
  apply cost_mono
  intro y _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (w.n_nonneg y)

theorem rank_thirds (w : Window) (P : ℕ) (h : w.Good P) :
    w.err (fun y => w.r y - 2/3) ≤
      (w.smoothCost P + w.zeroCost) + (w.breakCost + w.holeCost) :=
  (w.triangle w.r w.c (fun _ => 2/3)).trans
    (add_le_add (w.rank_core P h) (w.core_thirds fun y hy => (h.2 y hy).1))

theorem two_phase (w : Window) (P : ℕ) (h : w.Good P)
    (ht : ∀ y ∈ w.targets, TwoLayers (w.rows y)) (phase : ℕ → ℝ) :
    w.err (fun y => w.r y - (1-phase y)) ≤
      w.smoothCost P + w.zeroCost + w.err (fun y => w.a y - phase y) := by
  refine (w.triangle w.r w.c (fun y => 1-phase y)).trans (add_le_add (w.rank_core P h) ?_)
  apply cost_mono
  intro y hy
  by_cases q : w.n y = 0
  · simp only [q,zero_mul,le_refl]
  have eq : w.c y + w.a y = 1 := by
    unfold c a
    rw [← add_div, ← Nat.cast_add, two_exact _ (h.2 y hy).1 (ht y hy)]
    exact div_self q
  have t : w.c y - (1 - phase y) = -(w.a y - phase y) := by linarith
  simp only [t,abs_neg,le_refl]

end Window
open Window

variable (w : ℕ → Window) (P : ℕ → ℕ)

theorem to_probability (f : ℕ → ℕ → ℝ)
    (h : Tendsto (fun d => (w d).err (f d)) atTop (𝓝 0)) (e : ℝ) (he : 0 < e) :
    Tendsto (fun d => (w d).tail (f d) e) atTop (𝓝 0) := by
  apply squeeze_zero _ (fun d => (w d).markov (f d) he)
  · simpa using h.div_const e
  intro d
  apply cost_nonneg
  intro y _
  split
  · exact (w d).n_nonneg y
  · exact le_rfl

theorem wide_limit (hg : ∀ᶠ d in atTop, (w d).Good (P d))
    (hs : Tendsto (fun d => (w d).smoothCost (P d)) atTop (𝓝 0))
    (hz : Tendsto (fun d => (w d).zeroCost) atTop (𝓝 0))
    (hb : Tendsto (fun d => (w d).breakCost) atTop (𝓝 0))
    (hh : Tendsto (fun d => (w d).holeCost) atTop (𝓝 0)) :
    Tendsto (fun d => (w d).err (fun y => (w d).r y - 2/3)) atTop (𝓝 0) := by
  have up := (hs.add hz).add (hb.add hh)
  simp only [zero_add] at up
  exact tendsto_const_nhds.squeeze' up (Eventually.of_forall fun d => (w d).err_nonneg _)
    (hg.mono fun d hd => (w d).rank_thirds _ hd)

theorem wide_probability (hg : ∀ᶠ d in atTop, (w d).Good (P d))
    (hs : Tendsto (fun d => (w d).smoothCost (P d)) atTop (𝓝 0))
    (hz : Tendsto (fun d => (w d).zeroCost) atTop (𝓝 0))
    (hb : Tendsto (fun d => (w d).breakCost) atTop (𝓝 0))
    (hh : Tendsto (fun d => (w d).holeCost) atTop (𝓝 0)) (e : ℝ) (he : 0 < e) :
    Tendsto (fun d => (w d).tail (fun y => (w d).r y - 2/3) e) atTop (𝓝 0) :=
  to_probability w (fun d y => (w d).r y - 2/3) (wide_limit w P hg hs hz hb hh) e he

theorem two_limit (phase : ℕ → ℕ → ℝ)
    (hg : ∀ᶠ d in atTop, (w d).Good (P d))
    (ht : ∀ᶠ d in atTop, ∀ y ∈ (w d).targets, TwoLayers ((w d).rows y))
    (hs : Tendsto (fun d => (w d).smoothCost (P d)) atTop (𝓝 0))
    (hz : Tendsto (fun d => (w d).zeroCost) atTop (𝓝 0))
    (ha : Tendsto (fun d => (w d).err (fun y => (w d).a y - phase d y)) atTop (𝓝 0)) :
    Tendsto (fun d => (w d).err (fun y => (w d).r y - (1-phase d y))) atTop (𝓝 0) := by
  have up := (hs.add hz).add ha
  simp only [zero_add] at up
  exact tendsto_const_nhds.squeeze' up (Eventually.of_forall fun d => (w d).err_nonneg _)
    ((hg.and ht).mono fun d hd => (w d).two_phase _ hd.1 hd.2 _)

#print axioms Window.rank_core
#print axioms Window.core_thirds
#print axioms wide_probability
#print axioms two_limit
end RankAudit
