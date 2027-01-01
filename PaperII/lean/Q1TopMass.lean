import Q1TopLayer

/-! A uniform lower estimate using K distinct clock slices of the actual shell. -/
namespace Q1Top
open RankAudit RankAudit.Clock Q2Audit Finset Filter Topology
noncomputable section

variable {Y X b n K : ℕ}

/-- K can vary up to the smaller of the bandwidth and √(n/8).
No other growth or asymptotic condition on K is needed. -/
theorem lower (h : Regime Y X b n) (hk : 8*K^2 ≤ n) (hb : b+K ≤ n+1) :
    (K:ℝ) * n.centralBinom * ((Y:ℝ)/3^(n+1)) ≤
      32 * (shell Y X b (n+1)).mass := by
  let f := fun t => ∑ _x ∈ lines Y X b (n+1) t, (1:ℝ)
  have mass : (shell Y X b (n+1)).mass =
      ∑ t ∈ range (3*(n+1)+2), f t := by
    unfold f
    rw [shellSum (b:=b) h.high h.cap (fun _ => (1:ℝ))]
    simp [Window.mass,Window.n,shell]
  have inj : Set.InjOn (stamp n) ↑(range K) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have c := mem_range.mp hj
    exact stamp_inj n (by omega) (by omega) e
  have sub : (range K).image (stamp n) ⊆ range (3*(n+1)+2) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rw [mem_range,stamp]
    omega
  calc
    _ = ∑ _i ∈ range K, (n.centralBinom:ℝ) * ((Y:ℝ)/3^(n+1)) := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ i ∈ range K, 32*f (stamp n i) :=
      sum_le_sum fun _ e => layer h hk hb (mem_range.mp e)
    _ = 32 * ∑ t ∈ (range K).image (stamp n), f t := by
      rw [sum_image inj,mul_sum]
    _ ≤ _ := by
      rw [mass]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)

/-- Convenient quotient form for combining with a one-layer upper bound. -/
theorem ratio (h : Regime Y X b n) (hk : 8*K^2 ≤ n) (hb : b+K ≤ n+1) (hp : 0 < K) :
    (n.centralBinom:ℝ) * ((Y:ℝ)/3^(n+1)) / (shell Y X b (n+1)).mass ≤ 32 / K := by
  rw [div_le_div_iff₀ h.massPos (by positivity : (0:ℝ) < K),mul_comm _ (K:ℝ),← mul_assoc]
  exact lower h hk hb

theorem vanishes {Ys Xs bs : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, Regime (Ys n) (Xs n) (bs n) n)
    (wide : ∀ K : ℕ, ∀ᶠ n in atTop, bs n + K ≤ n+1) :
    Tendsto (fun n : ℕ => (n.centralBinom:ℝ) * ((Ys n:ℝ)/3^(n+1)) /
      (shell (Ys n) (Xs n) (bs n) (n+1)).mass) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => lt_of_lt_of_le ha
      (div_nonneg (by positivity) (Window.mass_nonneg _))
  intro a ha
  have e := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 32
  obtain ⟨K,hK,u⟩ := ((eventually_ge_atTop 1).and (e.eventually_lt_const ha)).exists
  filter_upwards [h,wide K,eventually_ge_atTop (8*K^2)] with n g w k
  exact lt_of_le_of_lt (ratio g k w hK) u

#print axioms lower
#print axioms ratio
#print axioms vanishes
end
end Q1Top
