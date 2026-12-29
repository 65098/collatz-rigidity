import ShellSlope

/-! Count the near-critical cuts by the heavy parity tail and the
low values on the full distinguished orbit. -/
namespace ShellSlope
open Finset CrossScale Clock24 RecordEncode ShellPull Q1Retention
variable {x z r L h : ℕ} {U : Finset ℕ}

def candidate (L x z : ℕ) :=
  z%2=1 ∧ ∃ r i, fast L (word z r) ∧ S^[r] z=S^[i] x

theorem short (l : 0<L) (p : 0<x) (a : candidate L x z)
    (b : width L h * 3^odds z h < 2^h) :
    ∃ t ≤ h, RecordShort.bounded z t (width L h) ∧ onOrbit x (run z t) := by
  obtain ⟨o,r,i,f,e⟩ := a
  have t : (word z r).sum ≤ h :=
    le_of_not_gt (fun u => b.not_ge (bounded l o f le_rfl u.le))
  have u := (Competition.WordClock.pathClock (path o r)).1
  rw [List.sum_reverse,e] at u
  obtain ⟨j,_,g⟩ := reach x p i
  exact ⟨_,t,fun s hs => bounded l o f (hs.trans t) hs,j,g.trans u.symm⟩

theorem shell (l : 0<L) (p : 0<x) (g : Function.Injective (run x))
    (b : U ⊆ Q3ShellCount.box h) (a : ∀ z ∈ U, candidate L x z) :
    U.card ≤ (heavy h (width L h)).card +
      (h+1)^2 * (RecordEarly.spine x (h+1)).card * (h*width L h+1) := by
  let V := U \ heavy h (width L h)
  have d (z) (hz : z ∈ V) : width L h * 3^odds z h < 2^h :=
    lt_of_not_ge (fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨b (mem_sdiff.mp hz).1,e⟩))
  have t := ShellPull.low (A:=width L h) (U:=V) g (sdiff_subset.trans b)
    (fun z hz => short l p (a z (mem_sdiff.mp hz).1) (d z hz))
    (fun z hz => (Nat.le_mul_of_pos_left _ (by unfold width; positivity)).trans (d z hz).le)
  have u : U ⊆ heavy h (width L h) ∪ V := by
    intro z hz
    by_cases e : z ∈ heavy h (width L h)
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,e⟩)
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add_left t _))

#print axioms short
#print axioms shell
end ShellSlope

