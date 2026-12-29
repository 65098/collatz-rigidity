import Proofs.ScheduleShell

namespace TimedSchedule
open DelaySchedule DelayBarrier SharedTrace ExitDeadline CrossScale Clock24 FloorVisits
open SharedShell PrimitiveRoots WordCover OddCharge Classical

/-- Both the arrival and the absence of an encounter are witnessed in
the selected shell. The anchor orbit itself has no time restriction. -/
def Clean (P : Nat → Prop) (d j k M h0 T : Nat) (U : Nat → Nat) (i : Nat) :=
  P (2^d+i) ∧ ¬Catch j (2^d) k M U i ∧ ¬Late (2^d) T h0 i ∧
    ∃ z, ∃ t≤T, Landing (2^j) (2^d+i) z t

/-- A late arrival is charged in the same exceptional set already used
to control Catch. There is no second copy of the deadline cost. -/
theorem rejected (d j J k M h w T W V : Nat) (U : Nat → Nat)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V) :
    20^J*tally (fun i => Catch j (2^d) k M U i ∨ Late (2^d) T (d+1-w*(J-1)) i) (2^d)
      ≤ ScheduleShell.cost d j J k M h w T W V := by
  let N := 2^d
  let h0 := d+1-w*(J-1)
  have b : 2^h0≤2^h := Nat.pow_le_pow_right (by decide) cut
  have c : 2^h≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2^j<N := by
    have q := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤d by omega)
    rw [Nat.pow_succ] at q
    have : 0<2^j := Nat.pow_pos (by decide)
    unfold N; omega
  have u : tally (fun i => Catch j N k M U i ∨ Late N T h0 i) N ≤
      tally (Weak j T N J k) N + tally (Captured (2^h-1) T N M U) N +
      tally (Late N T h0) N := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases r : Late N T h0 i
    · simp [bit,r]
    by_cases p : Catch j N k M U i
    · by_cases q : Weak j T N J k i
      · simp [bit,p,q,r]
      have a : ¬Late N T h i := fun f => r (fun t l => Nat.le_trans b (f t l))
      obtain ⟨z,t,l,f⟩ := p
      have s : t≤T := Nat.le_of_not_lt fun v =>
        a (fun y m => Nat.le_trans c (Nat.le_of_lt (l.2.2 y (by omega))))
      have y : Delayed j T N k M U i := ⟨z,t,s,l,f⟩
      have paid := DelayBarrier.reduce e margin gap y q a
      simp [bit,r,q,paid]; split <;> omega
    · simp [bit,p,r]
  have v := schedule d J w T start depth cap (by omega)
  rw [← time] at v
  change 2*T<2^h0 at cap
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (weak _ _ _ _ _ _ g (by omega) size)
    (SharedTrace.total _ _ _ _ _ _ _ _ (by omega) size2 (by omega) (by omega))) v

theorem combined (P : Nat → Prop) (d j J k M h w T W V : Nat) (U : Nat → Nat)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V) :
    20^J*shell P d ≤ 20^J*tally (Clean P d j k M (d+1-w*(J-1)) T U) (2^d) +
      ScheduleShell.cost d j J k M h w T W V := by
  let h0 := d+1-w*(J-1)
  let R := fun i => Catch j (2^d) k M U i ∨ Late (2^d) T h0 i
  have s : shell P d ≤ tally (Clean P d j k M h0 T U) (2^d) + tally R (2^d) := by
    unfold shell tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : P (2^d+i)
    · by_cases r : R i
      · simp [bit,p,r]
      have a : ¬Late (2^d) T h0 i := fun z => r (.inr z)
      have u : 2^h0≤2^j+1 := Nat.le_succ_of_le (Nat.pow_le_pow_right
        (by decide) (show h0≤j by unfold h0; omega))
      have t : Clean P d j k M h0 T U i :=
        ⟨p,fun z => r (.inl z),a,(firstOrLate (D:=d) (i:=i) (n:=T) u).resolve_right a⟩
      simp [bit,p,t,r]
    · simp [bit,p]
  have q := Nat.mul_le_mul_left (20^J) s
  rw [Nat.mul_add] at q
  exact Nat.le_trans q (Nat.add_le_add_left (rejected d j J k M h w T W V U
    large margin gap g start cut depth time cap size size2) _)

theorem retain (P : Nat → Prop) (C d j J k M h w T W V : Nat) (U : Nat → Nat)
    (pos : 2^d < 2*C*shell P d)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V)
    (small : 4*C*ScheduleShell.cost d j J k M h w T W V ≤ 20^J*2^d) :
    2^d < 4*C*tally (Clean P d j k M (d+1-w*(J-1)) T U) (2^d) := by
  have q := Nat.mul_le_mul_left (4*C) (combined P d j J k M h w T W V U
    large margin gap g start cut depth time cap size size2)
  have t := Nat.mul_lt_mul_of_pos_left pos (show 0<20^J from Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_left_comm (4*C) (20^J),Nat.mul_left_comm (4*C) (20^J)] at q
  apply Nat.lt_of_mul_lt_mul_left (a:=20^J)
  rw [Nat.mul_left_comm (20^J) (2*C),Nat.mul_assoc 2 C] at t
  rw [Nat.mul_left_comm (20^J) (4*C),Nat.mul_assoc 4 C] at q
  omega

end TimedSchedule
