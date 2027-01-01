import FloorRayTest
import HistoryCycle

namespace RayIntent
open GateTest CrossScale Clock24 Filter

theorem target :
    (∀ x, 0 < x → Converges x) ↔
    (∀ x : ℕ, 0 < x → Tendsto (FloorRayTest.scaled x) atTop (nhds 0)) ∧
      HistoryCycle.bounded := by
  constructor
  · intro h
    refine ⟨?_, HistoryCycle.equivalence.mpr (fun x p _ _ _ => h x p)⟩
    intro x p
    apply (FloorRayTest.limit x).mpr
    obtain ⟨i,b⟩ := h x p
    intro inj
    have e : run x (i+2) = run x i := by
      rw [shifted,b]
      decide
    have := inj e
    omega
  rintro ⟨r,h⟩ x p
  have c := HistoryCycle.equivalence.mp h
  have f (i j : ℕ) (l : i<j) (e : run x i=run x j) : Converges x := by
    have a : run (run x i) (j-i)=run x i := by
      rw [←shifted,Nat.add_sub_of_le l.le,e]
    obtain ⟨t,b⟩ := c _ (GateTest.pos x i p) (j-i) (by omega) a
    exact ⟨i+t,by rw [shifted,b]⟩
  by_contra k
  apply (FloorRayTest.limit x).mp (r x p)
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (k (f i j l e)).elim
  · exact l
  · exact (k (f j i l e.symm)).elim

#print axioms target
end RayIntent
