import ProfileClass
import ProfileVisit
import Mathlib.Analysis.Normed.Group.Tannery

/-! Uniform replacement of signed source charges by their merging-class representatives. -/
namespace ProfileReplace
open Filter Topology ProfileClass ProfileCharge FloorCanonical ProfileVisit

theorem weighted {f : O → ℝ} {M : ℝ} (a : ∀ x, |f x| ≤ M) :
    Summable (fun x : O => beta x.val * f x) := by
  refine Summable.of_norm_bounded (absolute.mul_right M) ?_
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (a x) (abs_nonneg _)

theorem group {F : ℕ → ℝ} {M : ℝ} (a : ∀ b, |F b| ≤ M) :
    HasSum (fun b : ℕ => κ * FloorLaw.mass b * F b)
      (∑' x : O, beta x.val * F (least x.val)) := by
  have s := weighted (f := fun x => F (least x.val)) (M := M) (fun x => a _)
  refine (s.hasSum.tsum_fiberwise (fun x : O => least x.val)).congr_fun ?_
  intro b
  rw [tsum_subtype _ (fun x : O => beta x.val * F (least x.val)),
    ← ((classSum b).mul_right (F b)).tsum_eq]
  apply tsum_congr
  intro x
  by_cases h : least x.val = b <;> simp [Set.indicator, h]

theorem uniform {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, (∀ z, |f z| ≤ 1) →
      |(∑' x : O, beta x.val * visit f n x.val) -
        (∑' b : ℕ, κ * FloorLaw.mass b * visit f n b)| ≤ ε * n := by
  obtain ⟨g, hg⟩ := ProfileVisit.replace
  let u (n : ℕ) (x : O) := |beta x.val| * min ((g x.val : ℝ) / n) 2
  have dom (n : ℕ) (x : O) : ‖u n x‖ ≤ |beta x.val| * 2 := by
    unfold u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
  have lim : Tendsto (fun n => ∑' x, u n x) atTop (𝓝 0) := by
    have pt (x : O) : Tendsto (fun n => u n x) atTop (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (g x.val : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [u] using (a.min (tendsto_const_nhds (x := (2 : ℝ)))).const_mul |beta x.val|
    simpa using tendsto_tsum_of_dominated_convergence (f := u) (g := fun _ => 0)
      (absolute.mul_right 2) pt (Eventually.of_forall dom)
  filter_upwards [lim.eventually (gt_mem_nhds e), eventually_gt_atTop 0] with n hn pn
  intro f hf
  rw [(group (bound hf n)).tsum_eq]
  have s := weighted (f := fun x => visit f n x.val) (M := n) (fun x => bound hf n _)
  have t := weighted (f := fun x => visit f n (least x.val)) (M := n) (fun x => bound hf n _)
  rw [← s.tsum_sub t]
  have m := (Summable.of_norm_bounded (absolute.mul_right 2) (dom n)).mul_right (n : ℝ)
  have p : 0 < (n : ℝ) := by exact_mod_cast pn
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (s.sub t).norm).trans
    (((s.sub t).norm.tsum_le_tsum ?_ m).trans ?_)
  · intro x
    change ‖beta x.val * visit f n x.val - beta x.val * visit f n (least x.val)‖ ≤ u n x * n
    unfold u
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc, min_mul_of_nonneg _ _ p.le,
      div_mul_cancel₀ _ p.ne']
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine le_min (hg x.val x.property n f hf) ?_
    linarith [abs_sub (visit f n x.val) (visit f n (least x.val)),
      bound hf n x.val, bound hf n (least x.val)]
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (le_of_lt hn) p.le

#print axioms group
#print axioms uniform
end ProfileReplace
