import FloorClock

/-! The finite miss count approximates the true bad count uniformly over
all longer deadlines, without assuming convergence or existence of a density. -/
namespace FloorGap
open FloorClock Finset GateTest Q3ShellCount FloorForce Filter Topology

theorem lower (h D : ℕ) : bad h ⊆ misses h D := by
  classical
  intro b hb
  obtain ⟨r,e⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  refine ⟨r,?_⟩
  intro u
  obtain ⟨i,_,f⟩ := mem_image.mp u
  exact e ⟨i,f⟩

theorem upper {h D : ℕ} (l : limit h ≤ D) :
    misses h D \ bad h ⊆ TimedMinimum.unresolved (2^h) := by
  classical
  intro b hb
  obtain ⟨m,n⟩ := mem_sdiff.mp hb
  obtain ⟨u,v⟩ := mem_filter.mp m
  have g : Converges b := by
    by_contra w
    exact n (mem_filter.mpr ⟨u,w⟩)
  apply mem_filter.mpr
  refine ⟨by simpa [box,pow_succ'] using u,?_⟩
  rintro ⟨i,t,w⟩
  rw [clock] at t
  have p := (Nat.two_pow_pos _).trans_le (mem_Ico.mp u).1
  obtain ⟨j,e⟩ := g
  exact v (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (t.trans l)),
    le_antisymm ((w j).trans e.le) (GateTest.pos b i p)⟩)

theorem uniform (C : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ D ≥ limit h,
      (bad h).card ≤ (misses h D).card ∧
      C*((misses h D).card - (bad h).card) < 2^h := by
  obtain ⟨K,u⟩ := eventually_atTop.mp (TimedMinimum.small C)
  filter_upwards [eventually_ge_atTop K] with h a
  intro D t
  refine ⟨card_le_card (lower ..),?_⟩
  rw [←card_sdiff_of_subset (lower h D)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card (upper t)))
    (u _ (a.trans Nat.lt_two_pow_self.le))

theorem ratio (d : ℕ → ℕ) (s : ∀ᶠ h in atTop, limit h ≤ d h) :
    Tendsto (fun h => ((misses h (d h)).card:ℝ)/2^h - (bad h).card/(2:ℝ)^h)
      atTop (𝓝 0) := by
  have t : Tendsto (fun h : ℕ => 2^h : ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun _ e => e.trans Nat.lt_two_pow_self.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (TimedMinimum.exactMin.comp t)
  · filter_upwards with h
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (lower h (d h)))) (by positivity))
  filter_upwards [s] with h l
  have a := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (upper l))
  rw [card_sdiff_of_subset (lower ..),Nat.cast_sub (card_le_card (lower ..))] at a
  simp only [Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat]
  rw [←sub_div]
  exact div_le_div_of_nonneg_right a (by positivity)

#print axioms lower
#print axioms upper
#print axioms uniform
#print axioms ratio
end FloorGap
