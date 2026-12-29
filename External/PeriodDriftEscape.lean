import PeriodMean
import PeriodDrift

/-!
A positive injective orbit forces positive linear cumulative drift at
every sufficiently large depth. The periodic case remains a separate hypothesis.
-/
namespace PeriodDriftEscape
open Filter CrossScale Clock24 PeriodDrift
noncomputable section

def rate (e : ℝ) : ℝ := min (e/2) 1 * (e/2)

theorem rate_pos {e : ℝ} (p : 0 < e) : 0 < rate e :=
  mul_pos (lt_min (half_pos p) zero_lt_one) (half_pos p)

/-- A single bad sparse set forces drift, up to the bounded edge term. -/
theorem forced {e : ℝ} (p : 0 < e) {N : ℕ} (h : ¬ PeriodTail.small N e) :
    rate e * N ≤ cumulative N + 3 := by
  have a : e/2 * N ≤ PeriodTail.tail N (e/2) := by
    by_contra! l
    apply h
    intro A s c
    apply (PeriodTail.split_bound (half_pos p).le s c).trans_lt
    linarith only [l]
  rw [rate, mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (le_min (half_pos p).le zero_le_one)).trans
    ((PeriodBudget.lower N (e/2)).trans (gap N).2)

theorem obstruction {x : ℕ} (p : 0 < x) (inj : Function.Injective (run x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * N ≤ cumulative N := by
  obtain ⟨y,o,u,h⟩ := PeriodMean.unit p inj
  obtain ⟨e,a,b⟩ := PeriodMean.obstruction o u h
  have v := rate_pos a
  refine ⟨rate e / 2, half_pos v, ?_⟩
  have big : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [b, big.eventually (eventually_gt_atTop (6 / rate e))] with N bad high
  have t := (div_lt_iff₀ v).mp high
  linarith only [forced a bad,t]

/-- The required depths may depend on the requested error. -/
theorem frequent
    (h : ∀ e : ℝ, 0 < e → ∃ᶠ N : ℕ in atTop, cumulative N < e * N)
    (cy : PeriodScan.cycles) : ∀ x, 0 < x → GateTest.Converges x := by
  apply PeriodMean.sufficient _ cy
  intro e p
  have v := rate_pos p
  have big : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  intro bad
  apply h _ (half_pos v)
  filter_upwards [bad, big.eventually (eventually_gt_atTop (6 / rate e))] with N b high
  have t := (div_lt_iff₀ v).mp high
  exact not_lt.mpr (by linarith only [forced p b,t])

theorem sufficient {d : ℕ → ℕ} (g : Tendsto d atTop atTop)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, cumulative (d i) < e * d i)
    (cy : PeriodScan.cycles) : ∀ x, 0 < x → GateTest.Converges x := by
  apply PeriodMean.sufficient _ cy
  intro e p bad
  obtain ⟨_,a,b⟩ := (((PeriodDrift.criterion g).mpr h e p).and (g.eventually bad)).exists
  exact b a

/-- It even suffices that the tested depths are unbounded, without monotonicity. -/
theorem unbounded {d : ℕ → ℕ} (g : ∀ L, ∃ i, L ≤ d i)
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, cumulative (d i) < e * d i)
    (cy : PeriodScan.cycles) : ∀ x, 0 < x → GateTest.Converges x := by
  apply frequent _ cy
  intro e p
  rw [frequently_atTop]
  intro L
  obtain ⟨I,a⟩ := eventually_atTop.mp (h e p)
  obtain ⟨i,b⟩ := g (L + (∑ j ∈ Finset.range I, d j) + 1)
  have r : I ≤ i := by
    by_contra! u
    have v := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr u)
    omega
  exact ⟨d i,by omega,a i r⟩

#print axioms forced
#print axioms obstruction
#print axioms frequent
#print axioms sufficient
#print axioms unbounded
end
end PeriodDriftEscape
