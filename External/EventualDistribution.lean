import EventualMinimumSeries
import ShellHarmonicHeight

/-! There is no loss of natural density at infinite minimum height. -/
namespace EventualMinimum
open Finset Filter Topology CrossScale FloorAtomTail EventualDensity
open ScaleCount (ratio)
open PeriodPropagation
open scoped Classical
noncomputable section

theorem complement (L : ℕ) :
    (∑ b ∈ range (2^L), mass b) + value (EventualDensity.high L) = 1 := by
  rw [finite]
  have t := (density (P:=fun x => minimum x ∈ range (2^L)) (stableSet (range (2^L)))).add (EventualDensity.natural L)
  apply tendsto_nhds_unique t
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop 0] with N q
  simp only [ratio,NetCount.num,mem_range,←add_div,←Nat.cast_add]
  have e : EventualDensity.high L = (fun x => ¬minimum x < 2^L) := by
    funext x; exact propext not_lt.symm
  rw [e,card_filter_add_card_filter_not,card_range,div_self (by positivity)]

theorem decay : Tendsto (fun L => value (EventualDensity.high L)) atTop (𝓝 0) := by
  have p := ShellHarmonicHeight.decay.const_mul 15
  have u := p.div_const saved
  rw [mul_zero,zero_div] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards with L
    exact ge_of_tendsto (EventualDensity.natural L)
      (Eventually.of_forall fun _ => (ScaleCount.unit ..).1)
  filter_upwards [eventually_ge_atTop 64] with L l
  rw [le_div_iff₀ saved_pos,mul_comm]
  exact tail l

theorem full : HasSum mass 1 := by
  have f (S : Finset ℕ) : (∑ y ∈ S, mass y) ≤ 1 := by
    rw [finite]
    exact le_of_tendsto (density (stableSet S))
      (Eventually.of_forall fun _ => (ScaleCount.unit ..).2)
  have v := summable_of_sum_le (show 0 ≤ mass from positive) f
  apply v.hasSum_iff.mpr
  apply le_antisymm (Real.tsum_le_of_sum_le (show 0 ≤ mass from positive) f)
  have u := decay.const_sub 1
  rw [sub_zero] at u
  apply le_of_tendsto u
  filter_upwards with L
  rw [←eq_sub_of_add_eq (complement L)]
  exact v.sum_le_tsum _ (fun y _ => positive y)

def μ (n b : ℕ) := ratio (fun x => minimum x=b) n

theorem nonneg (n b : ℕ) : 0≤μ n b := (ScaleCount.unit ..).1

theorem eventSum (n : ℕ) (B : Finset ℕ) :
    (∑ b ∈ B, μ n b) = ratio (fun x => minimum x ∈ B) n := by
    unfold μ ratio NetCount.num
    rw [←sum_div]
    congr 1
    have t (P : ℕ → Prop) : (((range n).filter P).card:ℝ) =
        ∑ x ∈ range n, if P x then (1:ℝ) else 0 := by simp
    simp_rw [t]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split <;> rename_i z
    · rw [sum_eq_single_of_mem (minimum x) z]
      · simp
      intro b _ n
      exact if_neg (Ne.symm n)
    apply sum_eq_zero
    intro b hb
    exact if_neg (by rintro rfl; exact z hb)

theorem prob {n : ℕ} (a : 0<n) : HasSum (μ n) 1 := by
  have z (b : ℕ) (l : b ∉ range n) : μ n b = 0 := by
    have d (x : ℕ) (h : x ∈ range n) : minimum x ≠ b :=
      fun e => l (mem_range.mpr (e ▸ lt_of_le_of_lt (min_le x 0) (mem_range.mp h)))
    suffices ∀ P : ℕ → Prop, (∀ x ∈ range n, ¬ P x) → ratio P n = 0 from this _ d
    intro P p
    rw [ratio,NetCount.num,filter_false_of_mem p]
    simp
  have e : HasSum (μ n) (∑ b ∈ range n, μ n b) := hasSum_sum_of_ne_finset_zero z
  rw [eventSum] at e
  have d (x : ℕ) (h : x ∈ range n) : minimum x ∈ range n :=
    mem_range.mpr (lt_of_le_of_lt (min_le x 0) (mem_range.mp h))
  have s (P : ℕ → Prop) (p : ∀ x ∈ range n, P x) : ratio P n = 1 := by
    rw [ratio,NetCount.num,filter_true_of_mem p,card_range,div_self (by positivity)]
  rw [s _ d] at e
  exact e

theorem variation : Tendsto (fun h => ∑' y, |μ h y - mass y|) atTop (𝓝 0) := by
  let F := fun h y => min (μ h y) (mass y)
  have p (h y) : 0 ≤ F h y := le_min (nonneg ..) (positive y)
  have g := tendsto_tsum_of_dominated_convergence (f:=F) (g:=mass)
    full.summable (by
      intro y
      simpa using (natural y).min (tendsto_const_nhds (x:=mass y))) (by
      filter_upwards with h
      intro y
      rw [Real.norm_eq_abs,abs_of_nonneg (p h y)]
      exact min_le_right ..)
  rw [full.tsum_eq] at g
  have d := (g.const_mul 2).const_sub 2
  norm_num at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with h a
  have s : Summable (F h) := Summable.of_nonneg_of_le (p h) (fun y => min_le_right ..)
    full.summable
  have t := ((prob a).add full).sub (s.hasSum.mul_left 2)
  rw [show (1:ℝ)+1=2 by norm_num] at t
  rw [←t.tsum_eq]
  apply tsum_congr
  intro y
  change μ h y + mass y - 2*min (μ h y) (mass y) = _
  rcases le_total (μ h y) (mass y) with a|a
  · rw [min_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]
    ring
  rw [min_eq_right a,abs_of_nonneg (sub_nonneg.mpr a)]
  ring

theorem empirical (P : ℕ → Prop) (n : ℕ) :
    (∑' b, if P b then μ n b else 0) = ratio (fun x => P (minimum x)) n := by
  let B := (range n).filter P
  have e (x : ℕ) (m : x ∈ range n) : minimum x ∈ range n :=
    mem_range.mpr (lt_of_le_of_lt (min_le x 0) (mem_range.mp m))
  have z (b : ℕ) (w : b ∉ B) : (if P b then μ n b else 0) = 0 := by
    split
    · rename_i v
      suffices ∀ Q : ℕ → Prop, (∀ x ∈ range n, ¬Q x) → ratio Q n = 0 from
        this _ (fun x m g => w (mem_filter.mpr ⟨g ▸ e x m,v⟩))
      intro Q q
      rw [ratio,NetCount.num,filter_false_of_mem q]; simp
    rfl
  rw [tsum_eq_sum z]
  have l : ∀ b ∈ B, (if P b then μ n b else 0) = μ n b :=
    fun _ m => if_pos (mem_filter.mp m).2
  rw [sum_congr rfl l,eventSum,ratio,ratio,NetCount.num,NetCount.num]
  congr 3
  ext x
  simp only [B,mem_filter]
  exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,e x t.1,t.2⟩⟩

theorem restrict (P : ℕ → Prop) {f : ℕ → ℝ} (p : ∀ x, 0≤f x) (s : Summable f) :
    Summable (fun b => if P b then f b else 0) := by
  apply Summable.of_nonneg_of_le _ _ s
  · intro b; split <;> simp [p b]
  intro b; split <;> simp [p b]

theorem uniform {ε : ℝ} (e : 0<ε) :
    ∀ᶠ n in atTop, ∀ P : ℕ → Prop,
    |ratio (fun x => P (minimum x)) n - ∑' b, if P b then mass b else 0| < ε := by
  filter_upwards [variation.eventually (gt_mem_nhds e),eventually_gt_atTop 0] with n a q
  intro P
  have u := (restrict P (nonneg n) (prob q).summable).sub (restrict P positive full.summable)
  rw [←empirical,←Summable.tsum_sub (restrict P (nonneg n) (prob q).summable)
    (restrict P positive full.summable),←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm u.norm).trans_lt
  apply lt_of_le_of_lt _ a
  apply Summable.tsum_le_tsum _ u.norm (((prob q).summable.sub full.summable).abs)
  intro b
  rw [Real.norm_eq_abs]
  by_cases h : P b <;> simp [h]

theorem law (P : ℕ → Prop) :
    Tendsto (ratio (fun x => P (minimum x))) atTop
      (𝓝 (∑' b, if P b then mass b else 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  exact (uniform e).mono fun n h => by rw [Real.dist_eq]; exact h P

theorem stable (x : ℕ) : FloorCanonical.least (minimum x) = FloorCanonical.least x := by
  have e (i : ℕ) : FloorCanonical.least (run x i) = FloorCanonical.least x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run,FloorLaw.stable,ih]
  exact e _

theorem classSum (y : ℕ) :
    HasSum (fun b => if FloorCanonical.least b=y then mass b else 0) (FloorLaw.mass y) := by
  have g := restrict (fun b => FloorCanonical.least b=y) positive full.summable
  have u := law (fun b => FloorCanonical.least b=y)
  simp_rw [stable] at u
  have v : Tendsto (ratio (fun x => FloorCanonical.least x=y)) atTop (𝓝 (FloorLaw.mass y)) :=
    ScaleLimit.density (P:=fun x => FloorCanonical.least x=y) (by intro x; simp only [FloorLaw.stable])
  have w := g.hasSum_iff.mpr (tendsto_nhds_unique u v)
  apply w.congr_fun
  intro b
  by_cases h : FloorCanonical.least b=y <;> simp [h]

#print axioms full
#print axioms variation
#print axioms uniform
#print axioms law
#print axioms classSum
end
end EventualMinimum
