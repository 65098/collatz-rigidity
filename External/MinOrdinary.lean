import MinThreshold
namespace MinOrdinary
open CrossScale Clock24 MinArrival MinDrift MinThreshold GateTest
noncomputable section
variable {x j i : ℕ}

def firstC (x t : ℕ) := (∀ r, TriplePath.C^[t] x ≤ TriplePath.C^[r] x) ∧
  ∀ r<t, TriplePath.C^[t] x < TriplePath.C^[r] x

theorem clock (x j : ℕ) : TriplePath.C^[j+odds x j] x = run x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [odds,run,show j+1+(odds x j+run x j%2) = j+odds x j+(1+run x j%2) by omega,
      Nat.add_comm (j+odds x j),Function.iterate_add_apply,ih]
    by_cases e : run x j%2=0
    · simp [T,TriplePath.C,e]
    have u : run x j%2=1 := by omega
    have v : (3*run x j+1)%2=0 := by omega
    simp [T,TriplePath.C,u,v,Function.iterate_succ_apply']

theorem order (x : ℕ) (h : j ≤ i) : j + odds x j ≤ i + odds x i := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ChargeLanding.splitOdds]
  omega

theorem firstTime (p : 0<x) (f : first x j) : firstC x (j+odds x j) := by
  unfold firstC
  rw [clock]
  constructor
  · intro r
    obtain ⟨i,⟨a,_⟩|⟨a,_⟩⟩ := TimedClock.track x r <;> rw [a] <;> have := f.1 i <;> omega
  intro r h
  obtain ⟨i,⟨a,b⟩|⟨a,b⟩⟩ := TimedClock.track x r
  · rw [a]
    exact f.2 _ (lt_of_not_ge (fun e => h.not_ge ((order x e).trans b.le)))
  rw [a]
  have := f.1 i
  have := GateTest.pos x i p
  omega

def ready (x : ℕ) := ∃ j, first x j ∧ firstC x (j+odds x j) ∧ close x j ∧ onTime x j
def pass (x : ℕ) := ∃ j, onTime x j ∧ run x j=1 ∧ TriplePath.C^[j+odds x j] x=1

theorem test (p : 0<x) (a : ready x) : pass x ↔ Converges x := by
  obtain ⟨j,f,_,_,v⟩ := a
  constructor
  · rintro ⟨i,_,g,_⟩
    exact ⟨i,g⟩
  intro h
  have e := (MinStats.converges p f).mp h
  exact ⟨j,v,e,(clock x j).trans e⟩
#print axioms firstTime
#print axioms test
end
end MinOrdinary
