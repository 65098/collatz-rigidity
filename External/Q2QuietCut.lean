-- Lean 4.30.0-rc2. An adaptive finite cut deletes the time derivative.
import Q2SignedVisits
namespace Q2QuietCut
open Finset Q2NetFlux PeriodMoment PeriodCap
noncomputable section
def diff (n x : ℕ) := cap (v (n+1) x) - cap (v n x)
def test (n H : ℕ) (e : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x≤H ∧ |diff n x|≤e x then 1 else 0

theorem net (n H : ℕ) (e : ℕ → ℝ) (u : H < 2*3^n) :
    |flux cap (test n H e) n - (Q2NetFlux.gain cap (test n H e) n -
       fee cap (test n H e) n + supply cap (test n H e) (n+1))| ≤
    ∑ x ∈ period n, min |diff n x| (max (e x) 0) := by
  let p := test n H e
  have h := step cap (by simp [cap]) p n
  have sub : period n ⊆ period (n+1) := by
    intro x X
    obtain ⟨a,b,c⟩ := mem_period.mp X
    exact mem_period.mpr ⟨a,by rw [pow_succ];omega,c⟩
  have z : balance cap p (n+1) = ∑ x ∈ period n,p x * cap (v (n+1) x) := by
    symm
    apply sum_subset sub
    intro x X M
    obtain ⟨a,_,c⟩ := mem_period.mp X
    have l : H<x := by
      by_contra! f
      exact M (mem_period.mpr ⟨a,f.trans_lt u,c⟩)
    simp [p,test,l.not_ge]
  rw [z] at h
  unfold balance at h
  rw [←sum_sub_distrib] at h
  rw [←h,sub_add_cancel_left,abs_neg]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x X
  rw [←mul_sub]
  unfold p test diff
  split
  next g =>
    rw [one_mul]
    exact le_min le_rfl (g.2.trans (le_max_left ..))
  rw [zero_mul,abs_zero]
  exact le_min (abs_nonneg _) (le_max_right ..)
#print axioms net
end
end Q2QuietCut
