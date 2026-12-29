import EventualNet
import FloorAtomTail

/-! Exact defect for a permanent minimum threshold, optionally restricted
to an invariant colour. Only upward exits of the initial segment contribute. -/
namespace EventualFloorFlow
open scoped Classical
open Finset Filter CrossScale Clock24 FloorAtomTail StreamEdge NetSum
noncomputable section
variable {G : ℕ → Prop} {N x : ℕ}

def high (N x : ℕ) := N ≤ minimum x
def exit (N x : ℕ) := x < N ∧ N ≤ minimum (T x)

theorem step (x : ℕ) : minimum x = min x (minimum (T x)) := by
  apply le_antisymm
  · refine le_min (min_le x 0) ?_
    let j := Classical.choose (TimedMinimum.attain (T x))
    have p := min_le x (1+j)
    rw [shifted] at p
    exact p
  suffices ∀ j, min x (minimum (T x)) ≤ run x j from this _
  intro j
  cases j with
  | zero => exact min_le_left _ _
  | succ i =>
    rw [Nat.add_comm,shifted]
    exact (min_le_right _ _).trans (min_le (T x) i)

theorem split (N x : ℕ) : high N x ↔ N ≤ x ∧ high N (T x) := by
  unfold high
  rw [step x,le_min_iff]

theorem stable (N : ℕ) : ∀ᶠ x in atTop, high N (T x) ↔ high N x := by
  filter_upwards [eventually_ge_atTop N] with x hx
  rw [split N x,and_iff_right hx]

theorem location (h : exit N x) :
    minimum x = x ∧ N ≤ 2*x ∧ x%2=1 ∧ 2*N ≤ 3*x+1 := by
  obtain ⟨u,v⟩ := h
  have q : N ≤ T x := v.trans (min_le _ 0)
  rw [step, min_eq_left (u.le.trans v)]
  unfold T at q
  split at q <;> omega

theorem changeOn (h : ∀ x, G (T x) ↔ G x) (N x : ℕ) :
    EventualNet.change (fun z => G z ∧ high N z) x =
      if G x ∧ exit N x then mass x else 0 := by
  dsimp only [EventualNet.change]
  simp only [h x, split N x]
  simp only [high,exit]
  by_cases q : x<N
  · simp [q,not_le.mpr q]
  by_cases v : G x ∧ N ≤ minimum (T x) <;> simp [q,le_of_not_gt q,v]

theorem change (N x : ℕ) : EventualNet.change (high N) x =
    if exit N x then mass x else 0 := by
  simpa using changeOn (G:=fun _ => True) (fun _ => Iff.rfl) N x

theorem correctedOn (h : ∀ x, G (T x) ↔ G x) (N : ℕ) :
    EventualNet.corrected (fun z => G z ∧ high N z) =
      net (fun z => G z ∧ high N z) -
        ∑ x ∈ range N, if G x ∧ exit N x then mass x else 0 := by
  unfold EventualNet.corrected
  rw [EventualNet.finite (N:=N) (by
    intro x hx
    rw [h,split N x,and_iff_right hx])]
  simp_rw [changeOn h]

theorem corrected (N : ℕ) : EventualNet.corrected (high N) =
    net (high N) - ∑ x ∈ range N, if exit N x then mass x else 0 := by
  simpa using correctedOn (G:=fun _ => True) (fun _ => Iff.rfl) N

#print axioms location
#print axioms correctedOn
#print axioms corrected
end
end EventualFloorFlow
