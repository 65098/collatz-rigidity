-- Lean 4.30.0-rc2 only. External: TurnSeries. Core: OrbitPrefix.
import TurnSeries
import OrbitPrefix
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OrbitBirthSeries
open OrbitPower OrbitPrefix OrbitBirth OrbitLeak GateTest
noncomputable section

def rate (f : ℕ → ℕ) (h : ℕ) : ℝ := (f (2^h) : ℝ)/2^h

theorem partialCount (f : ℕ → ℕ) (d : ℕ) :
    ∑ h ∈ Finset.range d, rate f h = 2*(acc f 1 d : ℝ)/2^d := by
  induction d with
  | zero => simp [acc]
  | succ d ih =>
    rw [Finset.sum_range_succ,ih,rate,acc,Nat.mul_one,pow_succ]
    push_cast
    field_simp

theorem transfer (bad : ∃ x, 0<x ∧ ¬Converges x) {f : ℕ → ℕ}
    (b : ∀ d, acc shell 1 d ≤ 2^d*(shell 1+1)+2*acc f 1 d) :
    ¬Summable (rate f) := by
  intro hs
  apply TurnSeries.not_summable bad
  change Summable (rate shell)
  apply summable_of_sum_range_le (c:=2*((shell 1 : ℝ)+1)+2*∑' h, rate f h)
    (fun i => by unfold rate; positivity)
  intro d
  have t := hs.sum_le_tsum (Finset.range d) (fun i _ => by unfold rate; positivity)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤2)))
  rw [partialCount,partialCount]
  have m : (acc shell 1 d : ℝ) ≤ 2^d*((shell 1 : ℝ)+1)+2*(acc f 1 d : ℝ) := by
    exact_mod_cast b d
  field_simp
  linarith

theorem later {f : ℕ → ℕ} (s : Summable (rate f)) :
    Summable (rate (fun x => f (2*x))) := by
  have h := ((summable_nat_add_iff 1).mpr s).mul_left (2:ℝ)
  refine h.congr fun i => ?_
  unfold rate
  rw [pow_succ' (2:ℕ),pow_succ (2:ℝ)]
  field_simp

theorem up (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (rate born) := by
  intro s
  apply transfer bad (f:=fun x => born (2*x)) _ (later s)
  intro d
  have e : debt 1 d=acc (fun x => born (2*x)) 1 d := by
    induction d with
    | zero => rfl
    | succ d h => rw [debt,acc,h,Nat.pow_succ',Nat.mul_assoc]
  rw [← e]
  exact (bounds 1 d).1

theorem death (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (rate down) :=
  fun s => transfer bad (fun d => (bounds 1 d).2.1) (later s)

theorem isolated (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (rate islands) := by
  apply transfer bad
  intro d
  have := (bounds 1 d).2.2
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.zero_le (2^d)
  omega

#print axioms up
#print axioms death
#print axioms isolated
end
end OrbitBirthSeries
