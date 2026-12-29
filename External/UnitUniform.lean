import UnitClock
import UnitWordBounds

/-! All statements below share one choice of the positive floor. -/
namespace UnitUniform
open StreamEdge PeriodMoment PeriodCap Finset CrossScale PeriodSpine Q1Retention
noncomputable section

def eta : ℝ := Classical.choose UnitWord.uniform
def delta : ℝ := eta/2

theorem eta_pos : 0 < eta := (Classical.choose_spec UnitWord.uniform).1
theorem floor : PeriodFloor.Floor eta := (Classical.choose_spec UnitWord.uniform).2
theorem delta_pos : 0 < delta := half_pos eta_pos
theorem delta_le_one : delta ≤ 1 := by
  have h := (floor 1 1 (by decide)).trans (PeriodAtom.bound 1 1)
  rw [pow_one] at h
  unfold delta
  linarith only [h]

theorem compare {k : ℕ} (hk : 1 ≤ k) (r y : ℕ) :
    delta * rho k y ≤ rho (k+r) y := UnitClock.compare floor eta_pos hk r y

theorem weighted {k : ℕ} (hk : 1 ≤ k) (r y : ℕ) :
    delta * v k y ≤ v (k+r) y := UnitClock.weighted floor eta_pos hk r y

theorem peak {N : ℕ} (hn : 1 ≤ N) (E : Finset ℕ) :
    delta^2 * (∑ y ∈ E, cap ((Icc 1 N).sup' (nonempty_Icc.mpr hn) (fun k => v k y))) ≤
      ∑ y ∈ E, cap (v N y) := UnitClock.peak floor eta_pos hn E

theorem triangle {x : ℕ} (a : x%2=1) (u : x%3≠0) {i n : ℕ} (l : i≤n) :
    eta / x ≤ v n (S^[i] x) := PeriodFloor.triangle floor eta_pos a u l

theorem linear {x : ℕ} (a : x%2=1) (u : x%3≠0)
    (h : Function.Injective (run x)) {n : ℕ} (l : x≤n) :
    ¬ PeriodTail.small n (eta/x) := PeriodFloor.linear floor eta_pos a u h l

#print axioms linear
#print axioms floor
#print axioms weighted
#print axioms peak
#print axioms triangle
end
end UnitUniform

