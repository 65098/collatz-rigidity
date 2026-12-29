import Q2NetFlux

/-! Local nonlinear balance on the actual shortcut graph. The potential p is
evaluated at both ends of every edge, including zero-odd-time even edges. -/
namespace PeriodFlux
open Finset CrossScale PeriodMoment PeriodCollision PeriodCap
noncomputable section

def kept (n x : ℕ) := v n x - v n x / (3*x+1)

variable (p : ℕ → ℝ)

def mass (n : ℕ) := ∑ x ∈ period n, p x * cap (v n x)
def rim (n : ℕ) := ∑ y ∈ Ioc (3^n) (2*3^n), p y * cap (v n y)
def localDrift (n : ℕ) :=
  (∑ y ∈ Icc 1 (3^(n+1)), p y *
    (cap (v (n+1) y) - cap (v (n+1) (2*y)) -
      cap (v (n+1) y - v (n+1) (2*y)))) -
  ∑ x ∈ period n, p x * (cap (v n x) - cap (kept n x))
def flux (n : ℕ) :=
  (∑ y ∈ Icc 1 (3^(n+1)), (p (2*y) - p y) * cap (v (n+1) (2*y))) +
  ∑ x ∈ period n, (p x - p (T x)) * cap (kept n x)

theorem balance (n : ℕ) :
    localDrift p n + rim p (n+1) =
      mass p (n+1) - mass p n + flux p n := by
  have a := Q2NetFlux.step cap (by simp [cap]) p n
  unfold Q2NetFlux.flux at a
  rw [add_comm (∑ x ∈ period n, _)] at a
  exact a.symm.trans (add_comm _ _)

theorem telescope (N : ℕ) :
    (∑ n ∈ range N, localDrift p n) + (∑ n ∈ range N, rim p (n+1)) =
      mass p N - mass p 0 + ∑ n ∈ range N, flux p n := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linarith only [ih,balance p n]

theorem closed (h : ∀ x, p x ≤ p (T x)) (n : ℕ) : flux p n ≤ 0 := by
  apply add_nonpos
  · apply sum_nonpos
    intro y _
    have e : T (2*y) = y := by unfold T; split <;> omega
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa only [e] using h (2*y) : p (2*y) ≤ p y))
      (cap_nonneg (v_nonneg _ _))
  · apply sum_nonpos
    intro x _
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h x))
      (cap_nonneg (sub_nonneg.mpr (div_le_self (v_nonneg n x) (by simp))))

theorem full (n : ℕ) : localDrift (fun _ => 1) n = PeriodDrift.drift n := by
  simp only [localDrift, one_mul, PeriodDrift.drift, PeriodLedger.merge, PeriodLedger.loss,kept]

#print axioms balance
#print axioms telescope
#print axioms closed
#print axioms full
end
end PeriodFlux
