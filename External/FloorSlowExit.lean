import FloorSlowRecord
import Q3ShellOdd
import EventualFloorFlow
import EventualLate
import PeriodSpine
import ShellTargetFirst

/-! A slow suffix before first reaching the permanent minimum after an exit. -/
namespace FloorSlowExit
open CrossScale Q1Retention FloorAtomTail EventualFloorFlow
variable {N a b J : ℕ}

theorem follow (e : exit N a) (i : ℕ) :
    S^[i] (S a)%2=1 ∧ S^[i] (S a)%3≠0 ∧
    minimum (T a) ≤ minimum (S^[i] (S a)) := by
  have o := (location e).2.2.1
  have t := tpos a (by omega)
  have u : T a % 3 ≠ 0 := by unfold T; split <;> omega
  obtain ⟨p,w,d,f⟩ := description (T a) t
  obtain ⟨j,_,q⟩ := reach _ p i
  have h : run (T a) (d+j) = S^[i] (S a) := by
    rw [Clock24.shifted,f]
    exact q
  exact ⟨PeriodSpine.oddIter p w i, h ▸ GateTest.unit _ (d+j) u,
    h ▸ EventualLate.tail (T a) (d+j)⟩

theorem short (e : exit N a) (h : minimum (T a) = b) : 2*S a < 3*b := by
  have o := (location e).2.2.1
  have l := e.1
  have v := e.2.trans h.le
  have p : S a ≤ T a := (PeriodSpine.strip 0 _).2
  unfold T at p
  split at p <;> omega

theorem shift {r : ℕ} (h : ShellTargetFirst.first b (S a) J) (l : r ≤ J) :
    ShellTargetFirst.first b (S^[r] (S a)) (J-r) := by
  constructor
  · rw [←Function.iterate_add_apply,Nat.sub_add_cancel l,h.1]
  intro i u
  rw [←Function.iterate_add_apply]
  exact h.2 _ (by omega)

theorem arrival (e : exit N a) (h : minimum (T a) = b) :
    ∃ J, ShellTargetFirst.first b (S a) J := by
  classical
  have u := (location e).2.2.1
  have t : T a % 3 ≠ 0 := by unfold T; split <;> omega
  have g := FloorAtomTail.unit (x:=T a)
    (GateTest.unit _ (Classical.choose (TimedMinimum.attain (T a))) t)
  let oddsVal := Clock24.odds (T a) (Classical.choose (TimedMinimum.attain (T a)))
  have p : ∃ j : ℕ, S^[j] (S a) = b := by
    refine ⟨oddsVal,?_⟩
    have w := Q3ShellOdd.project (T a) (Classical.choose (TimedMinimum.attain (T a)))
    change oddPart (minimum (T a)) = S^[oddsVal] (S a) at w
    rw [od _ g.1] at w
    exact w.symm.trans h
  exact ⟨Nat.find p,Nat.find_spec p,fun i l => Nat.find_min p l⟩

theorem record (e : exit N a) (h : minimum (T a) = b)
    (p : ShellTargetFirst.first b (S a) J) (l : 59 ≤ J) :
    ∃ r < 59, let z := S^[r] (S a)
      z%2=1 ∧ z%3≠0 ∧ minimum z=b ∧ 2*z<3*b ∧
      ShellTargetFirst.first b z (J-r) ∧
      ∀ i ≤ J-r, z^100 ≤ 2^i*(S^[i] z)^100 := by
  have m (i : ℕ) : b ≤ S^[i] (S a) :=
    (h.ge.trans (follow e i).2.2).trans (min_le _ 0)
  have o : 0 < b := (Nat.zero_le _).trans_lt (e.1.trans_le (e.2.trans h.le))
  obtain ⟨r,v,w,u,d⟩ := FloorSlowRecord.record (fun i => S^[i] (S a)) l o p.1
    (fun i _ => m i) (short e h)
  have q := shift p w
  have a₁ := follow e r
  refine ⟨r,v,a₁.1,a₁.2.1,le_antisymm ?_ (h.ge.trans a₁.2.2),u,q,?_⟩
  · obtain ⟨k,_,g⟩ := reach (S^[r] (S a)) (by have := a₁.1; omega) (J-r)
    exact (min_le _ k).trans_eq (g.trans q.1)
  intro i hi
  have s := d i hi
  rw [Nat.add_comm r i,Function.iterate_add_apply] at s
  exact s

#print axioms arrival
#print axioms record
end FloorSlowExit
