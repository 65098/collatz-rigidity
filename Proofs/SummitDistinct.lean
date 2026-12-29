import SummitDoubleFail
import SummitRunCount
import Proofs.SummitTripleFailure

namespace SummitDistinct
open SummitRuns SummitRunCount SummitTripleFailure GuardSummit StableEntry
open PrimitiveRoots OddCharge WordCover Classical

def Lost (s d w : Nat) (A : Nat → Nat) (i : Nat) :=
  F s d i=w ∧ Fails (A i) (Index s i)

theorem lower (s d N : Nat) (l : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) (w : Nat) :
    tally (fun i => F s d i=w) N - 2 ≤ tally (Lost s d w A) N := by
  have h : tally (fun i => F s d i=w) N ≤
      tally (fun i => Keep s d N A i ∧ F s d i=w) N + tally (Lost s d w A) N := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i b
    by_cases p : F s d i=w
    · by_cases u : Keep s d N A i
      · simp [bit,u,p]
      · have f := deeper (g i b) (fun v => u (SummitRunCount.guard g b v))
        simp [bit,Lost,p,f]
    · simp [bit,p]
  have z := SummitRunCount.two s d N l A g w
  omega

/-- A failed root occurs only once in its entire endpoint class. -/
theorem unique {s d N w i j : Nat} {A : Nat → Nat} (l : 2*d≤s)
    (g : ∀ i<N, Family (A i) (Index s i)) (b : i<N) (c : j<N)
    (x : Lost s d w A i) (y : F s d j=w) (e : A i=A j) : i=j := by
  by_cases h : i=j
  · exact h
  have q := g j c
  rw [← e] at q
  exact False.elim (x.2.1 (SummitDoubleFail.common (d:=d) (g i b) q
    (by unfold Index;omega) (by unfold Index;omega)
    (by unfold Index;omega) (x.1.trans y.symm)))

theorem injOn (s d N : Nat) (l : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) (w : Nat) :
    ∀ i<N, ∀ j<N, Lost s d w A i → Lost s d w A j → A i=A j → i=j :=
  fun _ b _ c x y e => unique l g b c x y.1 e

end SummitDistinct
