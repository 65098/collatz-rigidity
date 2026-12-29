import GapAverage
import Proofs.GapsOften
import ActiveQuarter
import GuardRunStack

namespace GapSeries
open OddCharge PrimitiveRoots AdjacentSmall GapsOften Finset

private theorem asSum (f : ℕ → ℕ) (n : ℕ) :
    (bill f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,Nat.cast_add,ih,sum_range_succ]

theorem normalize (K : ℕ → ℕ) (h : ℕ) :
    (bill (fun t => if h≤2*t then 2^(h+2-t)*tally (active (K t) t) (2^t) else 0) (h+1) : ℝ) =
    4*2^h * ∑ t ∈ range (h+1), if h≤2*t then ActiveWalk.rate (K t) t else 0 := by
  rw [asSum, mul_sum]
  apply sum_congr rfl
  intro t ht
  have l := mem_range.mp ht
  by_cases v : h≤2*t
  · simp only [if_pos v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ActiveWalk.rate]
    rw [← mul_div_assoc,eq_div_iff (by positivity),mul_right_comm,← pow_add,
      Nat.sub_add_cancel (by omega : t≤h+2),pow_add]
    ring
  simp [v]

theorem finite (K : ℕ → ℕ) (s : Summable (fun t => ActiveWalk.rate (K t) t)) (c : ℕ) :
    Summable (GuardRunStack.rate (fun h => exception K h c)) := by
  have a := GapAverage.summable (fun t => ActiveWalk.rate (K t) t)
    (fun t => by unfold ActiveWalk.rate; positivity) s
  apply Summable.of_nonneg_of_le (fun h => by unfold GuardRunStack.rate; positivity)
    _ (a.mul_left (4*(c:ℝ)))
  intro h
  have b := Nat.cast_le (α:=ℝ) |>.mpr (GapsOften.bound K h c)
  rw [Nat.cast_mul, Nat.cast_mul, normalize, Nat.cast_add, Nat.cast_one] at b
  unfold GuardRunStack.rate
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [b]

theorem power {a b : ℕ} (l : 4*b<a) (c : ℕ) :
    Summable (GuardRunStack.rate (fun h => exception (ActiveWalk.window a b) h c)) :=
  finite _ (ActiveWalk.Sharp.power l) c

open Lean in
run_cmd do
  for (n,deps) in #[
      (`GapSeries.normalize, #[``asSum]),
      (`GapSeries.finite, #[`GapAverage.summable, `GapSeries.normalize, `GapsOften.bound]),
      (`GapSeries.power, #[`GapSeries.finite, `ActiveWalk.Sharp.power])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end GapSeries
