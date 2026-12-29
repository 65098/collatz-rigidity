import PairDelay
import Proofs.TimedSchedule

namespace PairRetention
open PairDelay PrimitiveRoots WordCover OddCharge TripleAverage Classical

/-- Both orientations are tested. A loop is retained only when the
corresponding diagonal event is allowed. -/
def Good (P : Nat → Prop) (bad : Nat → Nat → Prop) (i v : Nat) :=
  P i ∧ P v ∧ ¬bad i v ∧ ¬bad v i

theorem column (N A R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (h : ∀ v<N, P v → A*tally (fun i => bad i v) N ≤ R) :
    A*pairs N N (fun i v => P v ∧ bad i v) ≤ tally P N * R := by
  unfold pairs
  rw [swap (fun i v => bit (P v ∧ bad i v)),Nat.mul_comm (tally _ _),tally,
    ← scale,← scale]
  apply HubVariance.mono
  intro v hv
  by_cases p : P v
  · simpa [p,bit,tally] using h v hv p
  · simp [bit,p,Competition.empty]

/-- A restricted, scaled version of PairDelay.bothCost. Each loss is
charged only to partners in P. The common denominator A need not divide R. -/
theorem scaled (N A R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (h : ∀ v<N, P v → A*tally (fun i => bad i v) N ≤ R) :
    A*tally P N * tally P N ≤ A*pairs N N (Good P bad) + 2*R*tally P N := by
  let f := fun i v => P v ∧ bad i v
  have loss : tally P N * tally P N ≤
      pairs N N (Good P bad) + (pairs N N f + pairs N N (fun i v => f v i)) := by
    unfold tally pairs
    rw [← TripleAverage.add,← TripleAverage.add,← scale]
    apply HubVariance.mono
    intro i _
    rw [Nat.mul_comm,← scale,← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro v _
    by_cases a : P i
    · by_cases b : P v
      · by_cases c : bad i v <;> by_cases d : bad v i <;> simp [bit,Good,f,a,b,c,d]
      · simp [bit,b]
    · simp [bit,a]
  have e : pairs N N f = pairs N N (fun i v => f v i) :=
    swap (fun i v => bit (f i v)) N N
  have g : A*pairs N N f ≤ tally P N*R := column N A R P bad h
  rw [← e] at loss
  have z := Nat.mul_le_mul_left A loss
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc A (tally P N)] at z
  rw [Nat.mul_comm (tally P N) R] at g
  rw [Nat.mul_assoc 2 R]
  omega

theorem lower (N R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (h : ∀ v<N, P v → tally (fun i => bad i v) N ≤ R) :
    (tally P N - 2*R) * tally P N ≤ pairs N N (Good P bad) := by
  have t := scaled N 1 R P bad (fun v hv p => by simpa using h v hv p)
  rw [Nat.one_mul,Nat.one_mul] at t
  rw [Nat.sub_mul]
  omega

theorem witness (N : Nat) (Q : Nat → Nat → Prop) (h : 0<pairs N N Q) :
    ∃ i<N, ∃ v<N, Q i v := by
  apply Classical.byContradiction
  intro no
  have z : pairs N N Q=0 := by
    unfold pairs
    refine Eq.trans ?_ (Competition.empty N)
    apply Competition.sumEq
    intro i hi
    refine Eq.trans ?_ (Competition.empty N)
    apply Competition.sumEq
    intro v hv
    have q : ¬Q i v := fun p => no ⟨i,hi,v,hv,p⟩
    simp [bit,q]
  omega

theorem existsGood (N R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (h : ∀ v<N, P v → tally (fun i => bad i v) N ≤ R)
    (many : 2*R < tally P N) :
    ∃ i<N, ∃ v<N, P i ∧ P v ∧ ¬bad i v ∧ ¬bad v i := by
  apply witness N (Good P bad)
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (lower N R P bad h)

theorem existsScaled (N A R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (h : ∀ v<N, P v → A*tally (fun i => bad i v) N ≤ R)
    (many : 2*R < A*tally P N) :
    ∃ i<N, ∃ v<N, P i ∧ P v ∧ ¬bad i v ∧ ¬bad v i := by
  apply witness N (Good P bad)
  have p : 0<tally P N := by
    by_cases e : tally P N=0
    · rw [e,Nat.mul_zero] at many;omega
    · omega
  have r := Nat.mul_lt_mul_of_pos_right many p
  have t := scaled N A R P bad h
  by_cases a : pairs N N (Good P bad)=0
  · rw [a,Nat.mul_zero] at t;omega
  · omega

end PairRetention
