import Proofs.PeriodicApprox

namespace DyadicSampling
open PrimitiveRoots PrimitiveTail PeriodicApprox OddCharge WordCover Classical

def Seq (P : Nat → Prop) (r b i : Nat) := P (b+2^r*i)
def Repeats (P : Nat → Prop) (p : Nat) := ∀ i, P (p+i) ↔ P i

theorem shift (P : Nat → Prop) (p : Nat) (h : Repeats P p) (b : Nat) :
    tally (fun i => P (b+i)) p = tally P p := by
  have t (a n : Nat) :
      tally (fun i => P (a+i)) n + bit (P (a+n)) =
      bit (P a)+tally (fun i => P (a+1+i)) n := by
    unfold tally
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill,bill,ih,show a+(n+1)=a+1+n by omega,Nat.add_assoc]
  induction b with
  | zero => simp
  | succ b ih =>
    have e := t b p
    rw [Nat.add_comm b p] at e
    have v : bit (P (p+b))=bit (P b) := by simp [bit,h b]
    rw [v] at e
    omega

theorem double (P : Nat → Prop) (p : Nat) (odd : p%2=1) (h : Repeats P p) :
    tally (fun i => P (2*i)) p = tally P p := by
  let E := fun i => P (2*i)
  have rep : Repeats E p := by
    intro i
    unfold E
    rw [show 2*(p+i)=p+(p+2*i) by omega,h,h]
  have a : (fun i => P (2*i+1)) = (fun i => E ((p+1)/2+i)) := by
    funext i
    unfold E
    rw [show 2*((p+1)/2+i)=p+(2*i+1) by omega,h]
  have q (n : Nat) : tally P (2*n)=tally E n+tally (fun i => P (2*i+1)) n := by
    unfold tally E
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [Nat.mul_succ,bill,bill,bill,bill,ih];dsimp only;omega
  have g := q p
  rw [a,shift E p rep] at g
  have v := repeatCount P p h 2 0
  simp only [Nat.add_zero,show tally P 0=0 from rfl] at v
  change tally E p=tally P p
  omega

theorem sample (P : Nat → Prop) (p : Nat) (odd : p%2=1) (h : Repeats P p)
    (r b : Nat) : Repeats (Seq P r b) p ∧ tally (Seq P r b) p=tally P p := by
  induction r with
  | zero =>
    rw [show Seq P 0 b=(fun i => P (b+i)) by funext i;simp [Seq]]
    constructor
    · intro i;dsimp only;rw [show b+(p+i)=p+(b+i) by omega,h]
    · exact shift P p h b
  | succ r ih =>
    have e : Seq P (r+1) b = fun i => Seq P r b (2*i) := by
      funext i
      simp only [Seq,Nat.pow_succ,Nat.mul_assoc]
    rw [e]
    refine ⟨?_,(double _ p odd ih.1).trans ih.2⟩
    intro i
    dsimp only
    rw [show 2*(p+i)=p+(p+2*i) by omega,ih.1,ih.1]

theorem boundarySample (r b k N : Nat) :
    let P := Seq (ShortPass (9*k)) r b
    period k*tally P N ≤ N*numerator k + period k*period k ∧
    N*numerator k ≤ period k*tally P N + period k*period k := by
  have odd (n : Nat) : 3^n%2=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  have p : Repeats (ShortPass (9*k)) (period k) := by
    intro i
    apply PrimitivePeriodic.periodic
    rw [Nat.add_comm];exact Nat.add_mod_right i (period k)
  obtain ⟨a,t⟩ := sample _ _ (odd _) p r b
  have q := boundaryOf _ _ N (Nat.pow_pos (by decide : 0<3)) a
  rw [t] at q
  exact q

theorem rejected (n k : Nat) :
    tally (ShortPass (9*k)) n = tally MinimalUnit n +
      tally (fun i => ShortPass (9*k) i ∧ ¬MinimalUnit i) n := by
  unfold tally
  rw [← TripleAverage.add]
  apply Competition.sumEq
  intro i _
  by_cases h : MinimalUnit i
  · simp [bit,h,PrimitivePeriodic.pass (n:=9*k) h]
  · simp [bit,h]

theorem thin (P : Nat → Prop) (r b N : Nat) (hb : b<2^r) :
    tally (Seq P r b) N ≤ tally P (2^r*N) := by
  have q := sumCover (Seq P r b) P (fun j i => j=b+2^r*i) N (2^r*N) 1
  rw [Nat.one_mul] at q
  apply q
  · intro i t h
    have a := Nat.mul_le_mul_left (2^r) t
    rw [Nat.mul_succ] at a
    exact ⟨_,by exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hb _) (by rw [Nat.add_comm];exact a),h,rfl⟩
  · intro j _ _
    apply CollatzResearch.exclusiveBill
    intro i _ u _ e g
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<2^r) (Nat.add_left_cancel (e.symm.trans g))

theorem sampleGap (r b k N : Nat) (hb : b<2^r) (h : 2^(9*k)≤N) :
    20^k*tally (Seq (ShortPass (9*k)) r b) N ≤
    20^k*tally (Seq MinimalUnit r b) N + (err k*2^r)*N + 20^k*offset k := by
  let F := fun i => ShortPass (9*k) i ∧ ¬MinimalUnit i
  have s : tally (Seq (ShortPass (9*k)) r b) N =
      tally (Seq MinimalUnit r b) N + tally (Seq F r b) N := by
    unfold tally
    rw [← TripleAverage.add]
    apply Competition.sumEq
    intro i _
    by_cases t : MinimalUnit (b+2^r*i)
    · simp [Seq,F,bit,t,PrimitivePeriodic.pass (n:=9*k) t]
    · simp [Seq,F,bit,t]
  have l := gap k (2^r*N) (Nat.le_trans h (Nat.le_mul_of_pos_left _ (by omega)))
  rw [rejected,Nat.mul_add,← Nat.mul_assoc (err k)] at l
  have v := Nat.mul_le_mul_left (20^k) (thin F r b N hb)
  rw [s,Nat.mul_add]
  unfold F at v ⊢
  omega
end DyadicSampling
