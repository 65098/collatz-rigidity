-- Lean 4.30.0-rc2. External/TurnSeries and GuardRunSeries
import TurnSeries
import GuardRunSeries
namespace GuardRunDeep
open GateTest GuardRunSeries CrossScale

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (fun h : ℕ => (left M Z h : ℝ)/2^h) :=
  transfer M Z room (TurnSeries.not_summable bad)

theorem root (bad : ∃ x, 0<x ∧ ¬Converges x) (a : ℕ → ℕ) :
    ¬Summable (fun h : ℕ =>
       (left (fun d => 2^(d/4)) (fun d => run (a d)) h : ℝ)/2^h) :=
  deep bad _ _ (fun _ => le_rfl)

#print axioms deep
#print axioms root
end GuardRunDeep
