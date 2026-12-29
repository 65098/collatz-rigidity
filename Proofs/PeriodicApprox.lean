import PrimitivePeriodic

namespace PeriodicApprox
open PrimitiveRoots PrimitiveTail PrimitivePeriodic OddCharge WordCover Classical

theorem mono (P : Nat → Prop) {a b : Nat} (h : a≤b) : tally P a ≤ tally P b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold tally at *; rw [← Nat.add_assoc a n 1,bill];omega

theorem cap (P : Nat → Prop) (n : Nat) : tally P n ≤ n := by
  unfold tally
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [bill]; unfold bit at *;split <;> omega

theorem repeatCount (P : Nat → Prop) (p : Nat) (h : ∀ i, P (p+i) ↔ P i) (q r : Nat) :
    tally P (q*p+r) = q*tally P p + tally P r := by
  have shift (n : Nat) : tally P (p+n) = tally P p + tally P n := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      unfold tally at *
      rw [← Nat.add_assoc p n 1,bill,bill,ih]
      simp only [bit,h n,Nat.add_assoc]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,show q*p+p+r=p+(q*p+r) by omega,shift,ih]
    omega

def period (k : Nat) := 3^(9*k+1)
noncomputable def numerator (k : Nat) := tally (ShortPass (9*k)) (period k)

theorem boundaryOf (P : Nat → Prop) (p N : Nat) (hp : 0<p) (h : ∀ i, P (p+i) ↔ P i) :
    p*tally P N ≤ N*tally P p+p*p ∧ N*tally P p ≤ p*tally P N+p*p := by
  let q := N/p
  let r := N%p
  have e : N=q*p+r := by unfold q r; rw [Nat.mul_comm,Nat.add_comm];exact (Nat.mod_add_div _ _).symm
  have u : r≤p := Nat.le_of_lt (Nat.mod_lt _ hp)
  have s := Nat.mul_le_mul_right p (Nat.le_trans (cap P r) u)
  have t := Nat.mul_le_mul u (cap P p)
  change p*tally P N ≤ N*tally P p+p*p ∧ N*tally P p ≤ p*tally P N+p*p
  rw [e,repeatCount P p h,Nat.mul_add,Nat.add_mul,← Nat.mul_assoc p q,Nat.mul_comm p q,Nat.mul_comm p (tally P r)]
  omega

theorem boundary (k N : Nat) :
    let P := ShortPass (9*k)
    period k*tally P N ≤ N*numerator k + period k*period k ∧
    N*numerator k ≤ period k*tally P N + period k*period k := by
  intro P
  let p := period k
  have hp : 0<p := Nat.pow_pos (by decide)
  have h (i : Nat) : P (p+i) ↔ P i := periodic (by rw [Nat.add_comm];exact Nat.add_mod_right i p)
  exact boundaryOf P p N hp h

theorem cutoff (P : Nat → Prop) (N M : Nat) (h : N≤M) :
    tally (fun x => x<N ∧ P x) M = tally P N := by
  have q (m : Nat) (b : m≤N) : tally (fun x => x<N ∧ P x) m=tally P m := by
    unfold tally
    apply Competition.sumEq
    intro i hi
    simp [Nat.lt_of_lt_of_le hi b]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => exact q N (Nat.le_refl _)
  | succ r ih =>
    unfold tally at *
    rw [← Nat.add_assoc N r 1,bill,ih]
    all_goals simp [bit] <;> omega

def err (k : Nat) := 44*(9*k+1)*19^k
def offset (k : Nat) := 2^(2*(9*k))

theorem gap (k N : Nat) (h : 2^(9*k) ≤ N) :
    20^k*tally (ShortPass (9*k)) N ≤
    20^k*tally MinimalUnit N + err k*N + 20^k*offset k := by
  have p : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  let d := N.log2+1
  have lo : N<2^d := Nat.lt_log2_self
  have hi : 2^d ≤ 2*N := by
    unfold d
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  have g : 9*k≤d := by
    apply Nat.le_of_not_gt
    intro t
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt t)
    omega
  have b := filtered d k (fun x => x<N) g
  rw [cutoff _ N _ (Nat.le_of_lt lo),cutoff _ N _ (Nat.le_of_lt lo)] at b
  apply Nat.le_trans b
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))
  unfold err
  rw [show 44=22*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem contained (k N : Nat) : tally MinimalUnit N ≤ tally (ShortPass (9*k)) N := by
  apply HubVariance.mono
  intro i _
  by_cases p : MinimalUnit i
  · simp [bit,p,pass (n:=9*k) p]
  · simp [bit,p]

end PeriodicApprox
