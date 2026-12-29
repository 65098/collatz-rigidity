-- External Lean 4.30.0-rc2. Signed flux across arbitrary tests.
import PeriodDrift
namespace Q2NetFlux
open Finset CrossScale PeriodMoment PeriodCollision PeriodCap
noncomputable section

def paid (n x : ℕ) := v n x - v n x / (3*x+1)
def balance (F : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ period n, p x * F (v n x)
def fee (F : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ period n, p x * (F (v n x) - F (paid n x))
def gain (F : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ y ∈ Icc 1 (3^(n+1)), p y * (F (v (n+1) y) - F (v (n+1) (2*y)) -
    F (v (n+1) y - v (n+1) (2*y)))
def supply (F : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ y ∈ Ioc (3^n) (2*3^n), p y * F (v n y)
def flux (F : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :=
  (∑ x ∈ period n, (p x - p (T x)) * F (paid n x)) +
  ∑ y ∈ Icc 1 (3^(n+1)), (p (2*y) - p y) * F (v (n+1) (2*y))

theorem incoming (F : ℝ → ℝ) (f : F 0 = 0) (p : ℕ → ℝ) (n : ℕ) :
    (∑ y ∈ Icc 1 (3^(n+1)), p y * F (v (n+1) y - v (n+1) (2*y))) =
      ∑ x ∈ period n, p (T x) * F (paid n x) := by
  have s : (period n).image T ⊆ Icc 1 (3^(n+1)) := by
    intro y Y
    obtain ⟨x,X,rfl⟩ := mem_image.mp Y
    exact PeriodFlow.target X
  have z (y : ℕ) (Y : y ∈ Icc 1 (3^(n+1))) (u : y ∉ (period n).image T) :
      p y * F (v (n+1) y - v (n+1) (2*y)) = 0 := by
    rw [PeriodFlow.row Y,add_sub_cancel_left,sum_eq_zero]
    · rw [f,mul_zero]
    intro x X
    exact if_neg (fun e => u (mem_image.mpr ⟨x,X,e⟩))
  rw [←sum_subset s z,sum_image (odd_inj n)]
  exact sum_congr rfl fun x X => by rw [odd_at X];rfl

theorem step (F : ℝ → ℝ) (f : F 0 = 0) (p : ℕ → ℝ) (n : ℕ) :
    flux F p n + (balance F p (n+1) - balance F p n) =
      gain F p n - fee F p n + supply F p (n+1) := by
  have h := PeriodSplit.split (n+1) (fun y => p y * F (v (n+1) y))
  unfold flux balance gain fee supply
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  linarith only [h,incoming F f p n]

theorem capEdge (p : ℕ → ℝ) (b : ∀ x, p x ≤ 1) (n : ℕ) :
    supply cap p (n+1) ≤ (2/3:ℝ)^(n+1) := by
  apply le_trans _ (PeriodDrift.injection (n+1)).2
  apply sum_le_sum;intro x _;exact mul_le_of_le_one_left (cap_nonneg (v_nonneg _ _)) (b x)
#print axioms step
#print axioms capEdge
end
end Q2NetFlux
