import TimelyJoint
import Proofs.TimedPair

namespace JointPair
open JointDelay SharedShell PrimitiveRoots TimedPair TimelyJoint WordCover Classical

/-- The joint loss is source-only, while the encounter depends on the partner. -/
def Bad (d j J k h0 T i v : Nat) :=
  Reject d j k h0 T i v ∨ Loss d j J k T i

theorem strongOfNotBad {P : Nat → Prop} {d j J k h0 T i v : Nat}
    (low : h0≤j) (p : P (2^d+i)) (a : ¬Bad d j J k h0 T i v) :
    Strong P d j J k 1 h0 T (fun _ => 2^d+v) i := by
  have u : ¬Reject d j k h0 T i v := fun z => a (.inl z)
  have e : ¬ExitDeadline.Late (2^d) T h0 i := fun z => u (.inr z)
  have bound : 2^h0≤2^j+1 := Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) low)
  exact ⟨⟨p,fun z => u (.inl z),e,
    (ExitDeadline.firstOrLate (D:=d) (i:=i) (n:=T) bound).resolve_right e⟩,fun z => a (.inr z)⟩

theorem column (d j J k h w T W V : Nat)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V) (v : Nat) :
    20^J*tally (fun i => Bad d j J k (d+1-w*(J-1)) T i v) (2^d) ≤
    ScheduleShell.cost d j J k 1 h w T W V + billAt d J k T*d := by
  let h0 := d+1-w*(J-1)
  have a : tally (fun i => Bad d j J k h0 T i v) (2^d) ≤
      tally (fun i => Reject d j k h0 T i v) (2^d) + tally (Loss d j J k T) (2^d) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : Reject d j k h0 T i v <;> simp [Bad,bit,p]
  have c := TimedSchedule.rejected d j J k 1 h w T W V (fun _ => 2^d+v)
    large margin gap (by omega) start cut depth time cap size size2
  have u := Nat.le_of_lt (Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide)
    (show d+1-w*(J-1)≤j by omega)))
  have e := JointDelay.total d j J k T (by omega) u g margin
  have q := Nat.mul_le_mul_left (20^J) a
  rw [Nat.mul_add] at q
  exact Nat.le_trans q (Nat.add_le_add c e)

/-- A single pair satisfies both joint estimates. All first-event tests use
that pair, with the other orbit treated as a one-element anchor list. -/
theorem retain (P : Nat → Prop) (C d j J k h w T W V : Nat)
    (pos : 2^d < 2*C*shell P d)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V)
    (small : 4*C*(ScheduleShell.cost d j J k 1 h w T W V + billAt d J k T*d) ≤ 20^J*2^d) :
    ∃ i<2^d, ∃ v<2^d, i≠v ∧
      Strong P d j J k 1 (d+1-w*(J-1)) T (fun _ => 2^d+v) i ∧
      Strong P d j J k 1 (d+1-w*(J-1)) T (fun _ => 2^d+i) v ∧
      Transfers (2^d+i) (2^d+v) j k T := by
  let R := ScheduleShell.cost d j J k 1 h w T W V + billAt d J k T*d
  let h0 := d+1-w*(J-1)
  have many : 2*R < 20^J*shell P d := by
    have u := Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_left pos
      (show 0<20^J from Nat.pow_pos (by decide)))
    rw [Nat.mul_left_comm (20^J) (2*C)] at u
    apply Nat.lt_of_mul_lt_mul_left (a:=2*C)
    rw [← Nat.mul_assoc,show 2*C*2=4*C by omega]
    exact u
  have col := column d j J k h w T W V large margin gap g start cut depth time cap size size2
  obtain ⟨i,hi,v,hv,p,q,a,b⟩ := PairRetention.existsScaled (2^d) (20^J) R
    (fun i => P (2^d+i)) (Bad d j J k h0 T) (fun v _ _ => col v) many
  have low : h0≤j := by unfold h0;omega
  obtain ⟨ne,e⟩ := TimedPair.transfer (d:=d) (k:=k) (T:=T) (i:=i) (v:=v)
    low (fun z => a (.inl z)) (fun z => b (.inl z))
  exact ⟨i,hi,v,hv,ne,strongOfNotBad low p a,strongOfNotBad low q b,e⟩

end JointPair
