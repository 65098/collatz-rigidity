-- Lean 4.30.0-rc2. The observation clocks need only escape pointwise, not uniformly.
import GuardMeterMask
namespace GuardMeterPrefix
open GuardMeterMask GuardMeterCut GuardArmStrip GuardRunStack GuardArmMeter
open PrimitiveRoots WordCover Finset Classical Filter GateTest
noncomputable section

theorem stable (H : ℕ) (T L : ℕ → ℕ → ℕ)
    (grow : ∀ h,Tendsto (fun i => T i h) atTop atTop) :
    ∀ᶠ i in atTop,raw (T i) (L i) H=mass i 0 H := by
  induction H with
  | zero => simp [raw,mass]
  | succ h ih =>
    filter_upwards [ih,same (h+1),same h,(grow h).eventually (same (h+1)),
      (grow h).eventually (same h)] with i p q r s t
    have z : mass (T i h) (L i h) (h+1)-mass (T i h) (L i h) h =
        mass i 0 (h+1)-mass i 0 h := by rw [s,t,q,r]
    unfold mass at z
    rw [sum_range_succ _ h,sum_range_succ _ h,add_sub_cancel_left,add_sub_cancel_left] at z
    unfold raw at *
    rw [sum_range_succ,p]
    unfold mass
    rw [sum_range_succ _ h]
    exact congrArg (_ + ·) z

theorem through (C : ℝ) (H : ℕ → ℕ) (T L : ℕ → ℕ → ℕ)
    (wide : Tendsto H atTop atTop)
    (grow : ∀ h,Tendsto (fun i => T i h) atTop atTop)
    (small : ∃ᶠ i in atTop,∃ A B,Allowed A ∧ Allowed B ∧
      GuardMeterMask.score (T i) (L i) A B (H i)≤C) :
    ∃ K : ℕ, ∀ J : ℕ, ∃ t≥J, ∃ l : ℕ, pass K t l=true := by
  apply GuardArmMeter.finite.mp
  intro x X
  by_contra bad
  obtain ⟨m,p⟩ := persistent ⟨x,X,bad⟩ (base+C)
  apply small
  filter_upwards [p,stable m T L grow,wide.eventually (eventually_ge_atTop m)] with i u s w
  rintro ⟨A,B,a,b,v⟩
  have y : raw (T i) (L i) m≤raw (T i) (L i) (H i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono w) (fun _ _ _ => by unfold rate;positivity)
  rw [s] at y
  exact (u 0).not_ge (y.trans ((GuardMeterMask.upper _ _ _ a b).trans (add_le_add le_rfl v)))
#print axioms stable
#print axioms through
end
end GuardMeterPrefix
