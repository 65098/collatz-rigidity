-- Lean 4.30.0-rc2. No lossAt assumption for a single gate.
import GuardClockRare
namespace GuardClockSingle
open GuardClockPool GuardClockLow GuardRunStack StripPartition ExitRecord Classical
open PrimitiveRoots WordCover
noncomputable section
theorem single : ∃ C : ℝ, 0≤C ∧ ∀ A R T L : ℕ,
    part R A T L ≤ GuardClockMeter.loss+2+C*((3*A).sqrt+1:ℝ) := by
  obtain ⟨C,p,w⟩ := GuardClockPool.budget
  refine ⟨C,p,fun A R T L => (part_le le_rfl R T L).trans (le_trans ?_ (w A (T+2)))⟩
  apply Finset.sum_le_sum
  intro h _
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally;apply HubVariance.mono
  intro x _
  by_cases b : slice A R A h x
  · simp [bit,b,b.1]
  simp [bit,b]

theorem escape (R : ℕ) : ∃ B, ∀ A≥B, ∀ T L, 0<part R A T L →
    ∃ u<R, ¬Bdd u := by
  obtain ⟨B,q⟩ := GuardClockLow.common R
  refine ⟨B,fun A v T L p => ?_⟩
  by_contra! e
  have m (x : ℕ) : ¬∃ u<R, matchAt A.sqrt A u x := by
    rintro ⟨u,l,f⟩
    obtain ⟨a,n,j,b,_,_,g⟩ := meeting f
    have := q u l (e u l) j
    omega
  apply p.not_ge
  apply Finset.sum_nonpos
  intro h _
  have z : tally (counted R A T L h) (2*2^h)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply FloorUnion.cover _ (fun _ _ => False)
    · intro x _ s
      exact False.elim (s.2.elim (m x) (m (x+1)))
    intro j l;omega
  rw [z];simp
#print axioms single
#print axioms escape
end
end GuardClockSingle
