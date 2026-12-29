import Proofs.PairRetention

namespace PairPrune
open PairDelay PrimitiveRoots WordCover OddCharge TripleAverage Classical

/-- A single column bound suffices for both orientations of the deletion.
No symmetry or product decomposition of F is assumed. -/
theorem prune (N A R : Nat) (F bad : Nat → Nat → Prop)
    (h : ∀ v<N, A*tally (fun i => bad i v) N ≤ R) :
    A*pairs N N F ≤
      A*pairs N N (fun i v => F i v ∧ ¬bad i v ∧ ¬bad v i) + 2*N*R := by
  let kept := fun i v => F i v ∧ ¬bad i v ∧ ¬bad v i
  have cost : A*pairs N N bad ≤ N*R := by
    have u (n : Nat) : tally (fun _ => True) n = n := by
      unfold tally
      induction n with
      | zero => rfl
      | succ n ih => rw [bill,ih];simp [bit]
    simpa only [true_and,u] using
      PairRetention.column N A R (fun _ => True) bad (fun v hv _ => h v hv)
  have loss : pairs N N F ≤ pairs N N kept +
      (pairs N N bad + pairs N N (fun i v => bad v i)) := by
    unfold pairs
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro v _
    by_cases p : F i v
    · by_cases q : bad i v <;> by_cases r : bad v i <;> simp [bit,kept,p,q,r]
    · simp [bit,p]
  have transpose : pairs N N bad = pairs N N (fun i v => bad v i) :=
    swap (fun i v => bit (bad i v)) N N
  rw [← transpose] at loss
  have g := Nat.mul_le_mul_left A loss
  rw [Nat.mul_add,Nat.mul_add] at g
  change A*pairs N N F ≤ A*pairs N N kept + 2*N*R
  rw [Nat.mul_assoc 2 N]
  omega

/-- If deletion costs at most half the guaranteed count, the retained
event still has density at least 1/(2C), stated without division. -/
theorem retain (N A R C : Nat) (F bad : Nat → Nat → Prop)
    (h : ∀ v<N, A*tally (fun i => bad i v) N ≤ R)
    (many : N*N ≤ C*pairs N N F) (small : 4*C*R ≤ A*N) (pos : 0<A) :
    N*N ≤ 2*C*pairs N N (fun i v => F i v ∧ ¬bad i v ∧ ¬bad v i) := by
  let K := pairs N N (fun i v => F i v ∧ ¬bad i v ∧ ¬bad v i)
  have s := Nat.mul_le_mul_left (2*C) (prune N A R F bad h)
  have t := Nat.mul_le_mul_left (2*A) many
  have u := Nat.mul_le_mul_right N small
  change 2*C*(A*pairs N N F) ≤ 2*C*(A*K + 2*N*R) at s
  rw [Nat.mul_add,Nat.mul_left_comm (2*C) A K,
    show 2*C*(2*N*R)=4*C*R*N by rw [show 4=2*2 by decide];ac_rfl,
    show 2*C*(A*pairs N N F)=2*A*(C*pairs N N F) by ac_rfl] at s
  rw [Nat.mul_assoc A N] at u
  rw [Nat.mul_assoc 2 A (N*N)] at t
  change N*N ≤ 2*C*K
  apply Nat.le_of_mul_le_mul_left _ pos
  omega

end PairPrune
