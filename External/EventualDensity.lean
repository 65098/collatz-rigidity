import EventualCore
import EventualScale
import EventualNet
import EventualOdd
import FloorAtomTail

/-! Natural density with a finite edge correction. In particular, a
lower bound on the entire future orbit defines an eventually stable set. -/
namespace EventualDensity
open Finset Filter Topology CrossScale ScaleCount EventualNet
open FloorAtomTail PeriodPropagation ShellInput
noncomputable section
variable {P : ℕ → Prop} {L : ℕ}

def value (P : ℕ → Prop) := 2*corrected P/ScaleLog.D

theorem density (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    Tendsto (ratio P) atTop (𝓝 (2*corrected P/ScaleLog.D)) :=
  EventualCore.density (fun _ k => EventualScale.all h k) (harmonic h)

theorem shell (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    Tendsto (FloorLaw.freq P) atTop (𝓝 (value P)) :=
  EventualCore.shell (density h)

theorem total (l : 64 ≤ L) (h : ∀ᶠ x in atTop, P (T x) ↔ P x)
    (p : ∀ x, 0<x → P x → ∀ i, 2^L ≤ run x i) :
    saved * value P ≤ 15 * ShellInput.cost L :=
  EventualOdd.total l h (density h) p

theorem step (x : ℕ) : minimum x = min x (minimum (T x)) := by
  have w (i : ℕ) : run x (i+1) = run (T x) i := by
    rw [Nat.add_comm,Clock24.shifted];rfl
  apply le_antisymm
  · refine le_min (min_le x 0) ?_
    unfold minimum
    rw [←w]
    exact min_le _ _
  have u (j : ℕ) : min x (minimum (T x)) ≤ run x j := by
    cases j with
    | zero => exact min_le_left ..
    | succ i => rw [w]; exact (min_le_right _ _).trans (min_le _ _)
  exact u _

def high (L x : ℕ) := 2^L ≤ minimum x

theorem stable (L : ℕ) : ∀ᶠ x in atTop, high L (T x) ↔ high L x := by
  filter_upwards [eventually_ge_atTop (2^L)] with x p
  rw [high,high,step x,le_min_iff,and_iff_right p]

theorem natural (L : ℕ) :
    Tendsto (ratio (high L)) atTop (𝓝 (value (high L))) := density (stable L)

theorem tail (l : 64 ≤ L) : saved * value (high L) ≤ 15 * ShellInput.cost L :=
  total l (stable L) (fun x _ m i => le_trans m (min_le x i))

#print axioms density
#print axioms total
#print axioms natural
#print axioms tail
end
end EventualDensity
