import FloorLaw

/-! There is no loss of mass among the exact classes. The finite
label distribution converges to the true class law in ℓ¹. -/
namespace FloorLaw
open Finset Filter Topology CrossScale Q3ShellCount FloorCanonical FloorMeet Classical
noncomputable section

theorem prob (h : ℕ) : HasSum (μ h) 1 := by
  have u := summable_of_sum_le (show 0 ≤ μ h from nonneg h) (atMost h)
  apply u.hasSum_iff.mpr
  let S := (box h).image (label h)
  have z : ∀ b ∉ S, μ h b = 0 := by
    intro b hb
    suffices ∀ P : ℕ → Prop, (∀ x ∈ box h, ¬P x) → freq P h=0 from
      this _ (fun x m p => hb (mem_image.mpr ⟨x,m,p⟩))
    intro P p
    rw [freq,filter_false_of_mem p]
    simp
  rw [tsum_eq_sum z,finite]
  suffices ∀ P : ℕ → Prop, (∀ b ∈ box h, P b) → freq P h = 1 from
    this _ (fun b hb => mem_image_of_mem _ hb)
  intro P p
  rw [freq,filter_true_of_mem p,FloorZeroOne.size]
  simp

theorem lower (c : ℕ) :
    ∃ b : ℕ, ∀ᶠ h : ℕ in atTop,
      1 ≤ freq (fun x => least x ≤ b) h + ((high h b).card:ℝ)/2^h ∧
      c*(high h b).card < 2^h := by
  obtain ⟨b,_,t⟩ := tight c
  refine ⟨b,?_⟩
  filter_upwards [t] with h u
  refine ⟨?_,u _ le_rfl⟩
  suffices ∀ P : ℕ → Prop, (∀ x ∈ box h, x ∉ high h b → P x) →
      1 ≤ freq P h + ((high h b).card:ℝ)/2^h by
    apply this
    intro x hx n
    have r : 0<x := (Nat.two_pow_pos _).trans_le (mem_Ico.mp hx).1
    have g : low h x ≤ b := le_of_not_gt (fun v => n (mem_filter.mpr ⟨hx,v⟩))
    obtain ⟨i,_,d⟩ := exists_mem_eq_inf'
      (show (range (early h+1)).Nonempty by simp) (run x)
    exact ((spec r).2.2 _ (GateTest.pos x i r) ⟨i,0,rfl⟩).trans (d.ge.trans g)
  intro P p
  have a : box h ⊆ (box h).filter P ∪ high h b := by
    intro x hx
    by_cases d : x ∈ high h b
    · exact mem_union.mpr (.inr d)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,p x hx d⟩))
  rw [freq,←add_div,one_le_div (by positivity)]
  have y := (card_le_card a).trans (card_union_le ..)
  rw [FloorZeroOne.size] at y
  exact_mod_cast y

theorem partialMass (S : Finset ℕ) :
    (∑ y ∈ S, mass y) = density (fun x => least x ∈ S) := by
  have v := tendsto_finset_sum S (f:=fun y h => μ h y) (fun y _ => point y)
  simp_rw [finite] at v
  exact tendsto_nhds_unique v (subset_law fun x => x ∈ S)

theorem full : HasSum mass 1 := by
  have f (S : Finset ℕ) : (∑ y ∈ S, mass y) ≤ 1 := by
    exact le_of_tendsto (tendsto_finset_sum S (f:=fun y h => μ h y) (fun y _ => point y))
      (Eventually.of_forall fun h => atMost h S)
  have v := summable_of_sum_le (show 0 ≤ mass from positive) f
  apply v.hasSum_iff.mpr
  apply le_antisymm (Real.tsum_le_of_sum_le (show 0 ≤ mass from positive) f)
  by_contra! d
  obtain ⟨c,q⟩ := exists_nat_gt (1/(1-∑' y, mass y))
  have p : 0 < (c:ℝ) := (one_div_pos.mpr (sub_pos.mpr d)).trans q
  have t := (one_div_lt (sub_pos.mpr d) p).mp q
  obtain ⟨b,l⟩ := lower c
  have a := law (P:=fun x => least x ∈ range (b+1)) (by intro x; dsimp; rw [stable])
  have e : 1 ≤ (∑ y ∈ range (b+1), mass y) + 1/(c:ℝ) := by
    rw [partialMass]
    apply ge_of_tendsto (a.add_const (1/(c:ℝ)))
    filter_upwards [l] with h u
    simp only [mem_range,Nat.lt_succ_iff]
    apply u.1.trans
    apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) p,one_mul,mul_comm]
    exact_mod_cast u.2.le
  linarith only [e,t,v.sum_le_tsum (range (b+1)) (fun y _ => positive y)]

theorem variation : Tendsto (fun h => ∑' y, |μ h y - mass y|) atTop (𝓝 0) := by
  let F := fun h y => min (μ h y) (mass y)
  have p (h y) : 0 ≤ F h y := le_min (nonneg ..) (positive y)
  have g := tendsto_tsum_of_dominated_convergence (f:=F) (g:=mass)
    full.summable (by
      intro y
      simpa using (point y).min (tendsto_const_nhds (x:=mass y))) (by
      filter_upwards with h
      intro y
      rw [Real.norm_eq_abs,abs_of_nonneg (p h y)]
      exact min_le_right ..)
  rw [full.tsum_eq] at g
  have d := (g.const_mul 2).const_sub 2
  norm_num at d
  apply d.congr'
  filter_upwards with h
  have s : Summable (F h) := Summable.of_nonneg_of_le (p h) (fun y => min_le_right ..)
    full.summable
  have t := ((prob h).add full).sub (s.hasSum.mul_left 2)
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

theorem zero : mass 0 = 0 := by
  have v := law (P:=fun x => least x = 0) (by intro x; dsimp; rw [stable])
  apply tendsto_nhds_unique v
  apply tendsto_nhds_of_eventually_eq
  filter_upwards with h
  suffices ∀ P : ℕ → Prop, (∀ x ∈ box h, ¬P x) → freq P h=0 from
    this _ (fun x hx => (spec ((Nat.two_pow_pos _).trans_le (mem_Ico.mp hx).1)).1.ne')
  intro P p
  rw [freq,filter_false_of_mem p]
  simp

#print axioms zero
#print axioms full
#print axioms variation
end
end FloorLaw
