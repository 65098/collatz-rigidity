import UnitTailGood
import UnitWord
import Q3ShellOdd

/-! At an odd target the terminal odd count determines the terminal
clock, even for trajectories with cycles. -/
namespace FloorGoodMass
open UnitWord UnitTail Q1Retention CrossScale Clock24 Competition.WordClock
open scoped Classical
variable {y i : ℕ} {w : List ℕ}

noncomputable def words (y i : ℕ) := (good 500 i).filter (legal y)

theorem start {x : ℕ} (o : y%2=1) (a : Path x w y) : x%2=1 := by
  cases a with
  | nil => exact o
  | cons p _ _ _ => exact p

theorem endOdd (o : y%2=1) (a : legal y w) : endpoint y w%2=1 :=
  start o (rebuild y w.reverse a)

theorem timing (a : legal y w) :
    run (endpoint y w) w.sum=y ∧ odds (endpoint y w) w.sum=w.length := by
  obtain ⟨u,v,_⟩ := pathClock (rebuild y w.reverse a)
  rw [List.sum_reverse] at u v
  rw [List.length_reverse] at v
  exact ⟨u,v⟩

theorem back (o : y%2=1) (a : legal y w) (t : w.length = i) :
    S^[i] (endpoint y w) = y := by
  have p := Q3ShellOdd.project (endpoint y w) w.sum
  rw [(timing a).1,(timing a).2,t,od y o,od _ (endOdd o a)] at p
  exact p.symm

theorem clock {x t r : ℕ} (o : y%2=1) (e : run x t=y)
    (q : odds x t=odds x r) : r ≤ t := by
  by_contra! l
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ r by omega)
  rw [d,ChargeLanding.splitOdds,odds,e,o] at q
  omega

theorem same {u : List ℕ} (o : y%2=1) (a : legal y w) (b : legal y u)
    (l : w.length=u.length) (e : endpoint y w=endpoint y u) : w=u := by
  obtain ⟨p,q⟩ := timing a
  obtain ⟨r,s⟩ := timing b
  rw [e] at p q
  have z := q.trans (l.trans s.symm)
  exact UnitWord.injective a b (le_antisymm (clock o r z.symm) (clock o p z)) e

theorem inj (o : y%2=1) : Set.InjOn (endpoint y) (↑(words y i) : Set (List ℕ)) := by
  intro w hw u hu e
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hw
  obtain ⟨c,d⟩ := Finset.mem_filter.mp hu
  exact same o b d ((mem_good.mp a).1.trans (mem_good.mp c).1.symm) e

#print axioms endOdd
#print axioms back
#print axioms inj
end FloorGoodMass
