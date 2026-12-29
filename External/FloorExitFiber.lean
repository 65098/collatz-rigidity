import EventualFloorFlow
import Q3ShellOdd

/-! Fixed-depth ancestors of permanent exits form an antichain and
their minima reach those exits within the same depth budget. -/
namespace FloorExitFiber
open Finset FloorAtomTail Q1Retention CrossScale Clock24
open EventualFloorFlow (exit)
open scoped Classical
variable {N d z : ℕ} {E : Finset ℕ}

noncomputable def F (N d : ℕ) (E : Finset ℕ) :=
  (range N).filter fun a => good a ∧ ∃ r≤d, S^[r] a ∈ E

theorem mem : z ∈ F N d E ↔ z<N ∧ good z ∧ ∃ r≤d, S^[r] z ∈ E := by
  rw [F,mem_filter,mem_range]

theorem after (a : exit N z) {k : ℕ} (l : 0<k) : N ≤ S^[k] z := by
  have o := (EventualFloorFlow.location a).2.2.1
  obtain ⟨j,w,e⟩ := reach z (by omega) k
  obtain ⟨i,r⟩ := Nat.exists_eq_add_of_le (show 1≤j by omega)
  rw [←e,r,shifted]
  exact a.2.trans (min_le (T z) i)

theorem separate (a : ∀ y ∈ E, exit N y) (v : S^[d] z ∈ E)
    {k : ℕ} (l : 0<k) : S^[d] (S^[k] z) ∉ E := by
  rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
  exact fun e => (a _ e).1.not_ge (after (a _ v) l)

theorem cover (a : ∀ y ∈ E, exit N y) (o : z%2=1) (u : z%3≠0)
    (v : S^[d] z ∈ E) : minimum z ∈ F N d E := by
  obtain ⟨t,_,q⟩ := reach z (by omega) d
  have l : minimum z < N := (min_le z t).trans_lt (q.trans_lt (a _ v).1)
  let j := Classical.choose (TimedMinimum.attain z)
  have g : good (minimum z) := FloorAtomTail.unit (GateTest.unit z j u)
  have e : S^[odds z j] z=minimum z := by
    have h := Q3ShellOdd.project z j
    rw [od _ o,show run z j=minimum z from rfl,od _ g.1] at h
    exact h.symm
  have w : odds z j ≤ d := by
    by_contra! h
    have p := after (a _ v) (show 0<odds z j-d by omega)
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel h.le,e] at p
    exact l.not_ge p
  refine mem.mpr ⟨l,g,_,Nat.sub_le d (odds z j),?_⟩
  rw [←e,←Function.iterate_add_apply,Nat.sub_add_cancel w]
  exact v

#print axioms after
#print axioms separate
#print axioms cover
end FloorExitFiber
