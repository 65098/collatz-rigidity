import LandingSpan
namespace C2Landing
open LandingSpan LandingBudget LandingLinear LandingAverage
open Classical CrossScale Clock24 Finset FloorVisits GuardClockTail TernaryBand
open LandingDeviation DensityLanding LandingSupport IslandPortRatioRelayFiber
open DensityDescent PortResidualMask
noncomputable section
variable {x y z v s b t u : ℕ}

theorem common (a : 2^40 ≤ s) (u : b ∈ levels s) : ∃ j, times s b ⊆ Ico j (j+span s) := by
  rcases (times s b).eq_empty_or_nonempty with e|v
  · exact ⟨0, by simp [e]⟩
  let j := (times s b).min' v
  obtain ⟨l,y,c,g,z,w,r⟩ := mem_filter.mp (show j ∈ times s b from min'_mem _ v)
  obtain ⟨lo,hi⟩ := mem_Icc.mp u
  have bnd {i y z : ℕ} (i1 : i ∈ range (steps (bits s))) (Y : Band s y)
      (good : y ∉ blocked (bits s)) (land : Landing (2^b) y z i) :
      |dev y i| ≤ error s := by
    have m := mem_range.mp i1
    unfold steps at m
    exact clock a lo hi (Y.2.trans (width s).1).le good land (by omega)
  have sub : times s b ⊆ Ico j (j+span s) := by
    intro i I
    obtain ⟨k,x,X,G,v,V,L⟩ := mem_filter.mp I
    have q := mem_range.mp k
    have Z := LandingLinear.wide a lo
    exact mem_Ico.mpr ⟨min'_le _ _ I,near (separate X c L r (by omega) V)
      (bnd k X G L) (bnd l c g r)⟩
  exact ⟨j,sub⟩

theorem all_levels (y T : ℕ) : Summable (spent y T) ∧ ∑' b, spent y T b ≤ 2*(T:ℝ) := by
  have p : ∀ b, 0 ≤ spent y T b := fun b => sum_nonneg fun _ _ => nonneg ..
  exact ⟨summable_of_sum_le p (budget y T),Real.tsum_le_of_sum_le p (budget y T)⟩

theorem half (a : 2^40 ≤ s) (y : ℕ) :
    (levels s).card ≤ 2*((levels s).filter fun b => spent y (steps (bits s)) b ≤ 88).card := by
  apply many y _ (K:=88) (by decide)
  have := clocks a
  simp only [levels,Nat.card_Icc]
  omega

#print axioms common
#print axioms all_levels
#print axioms half
end
end C2Landing
