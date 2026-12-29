import Proofs.PairRetention

namespace TimedPair
open DelaySchedule ExitDeadline SharedShell PrimitiveRoots PairDelay FloorVisits CrossScale

/-- The first index is the tested source. The second index sets the anchor. -/
def Reject (d j k h0 T i v : Nat) :=
  Catch j (2^d) k 1 (fun _ => 2^d+v) i ∨ Late (2^d) T h0 i

/-- Both orientations refer to the same pair, landing labels and truncations.
The first point seen along x can differ from the first point seen along y. -/
def Transfers (x y j k T : Nat) :=
  ∃ z w t s, t≤T ∧ s≤T ∧ Landing (2^j) x z t ∧ Landing (2^j) y w s ∧
    Clear x y (t+9*k) ∧ Clear y x (s+9*k) ∧
    (∀ Q : Nat → Prop, Event Q x y ↔ Event Q (run z (9*k)) (run w (9*k))) ∧
    (∀ Q : Nat → Prop, Event Q y x ↔ Event Q (run w (9*k)) (run z (9*k)))

theorem transfer {d j k h0 T i v : Nat} (low : h0≤j)
    (a : ¬Reject d j k h0 T i v) (b : ¬Reject d j k h0 T v i) :
    i≠v ∧ Transfers (2^d+i) (2^d+v) j k T := by
  have bound : 2^h0≤2^j+1 := Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) low)
  obtain ⟨z,t,p,l⟩ := (firstOrLate (D:=d) (i:=i) (n:=T) bound).resolve_right
    (fun y => a (.inr y))
  obtain ⟨w,s,q,r⟩ := (firstOrLate (D:=d) (i:=v) (n:=T) bound).resolve_right
    (fun y => b (.inr y))
  have u : ¬Catch j (2^d) k 1 (fun _ => 2^d+v) i := fun y => a (.inl y)
  have f : ¬Catch j (2^d) k 1 (fun _ => 2^d+i) v := fun y => b (.inl y)
  refine ⟨?_,z,w,t,s,p,q,l,r,PairDelay.clear l u,PairDelay.clear r f,
    fun Q => PairDelay.reduce Q l r u f,fun Q => PairDelay.reduce Q r l f u⟩
  intro e
  exact PairDelay.clear l u 0 (Nat.zero_le _) ⟨0,by rw [e]⟩


/-- Keep both endpoints in the original shell predicate. The same one-anchor
budget suffices because each directional loss is summed only over P. -/
theorem retain (P : Nat → Prop) (C d j J k h w T W V : Nat)
    (pos : 2^d < 2*C*shell P d)
    (large : j<d) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (start : 2≤J)
    (cut : d+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤d+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(d+1-w*(J-1)))
    (size : T*(2*2^d)<2^j*W) (size2 : T*(2*2^d)<(2^h-1)*V)
    (small : 4*C*ScheduleShell.cost d j J k 1 h w T W V ≤ 20^J*2^d) :
    ∃ i<2^d, ∃ v<2^d, i≠v ∧ P (2^d+i) ∧ P (2^d+v) ∧
      Transfers (2^d+i) (2^d+v) j k T := by
  let R := ScheduleShell.cost d j J k 1 h w T W V
  let h0 := d+1-w*(J-1)
  have many : 2*R < 20^J*shell P d := by
    have u := Nat.lt_of_le_of_lt small (Nat.mul_lt_mul_of_pos_left pos
      (show 0<20^J from Nat.pow_pos (by decide)))
    rw [Nat.mul_left_comm (20^J) (2*C)] at u
    apply Nat.lt_of_mul_lt_mul_left (a:=2*C)
    rw [← Nat.mul_assoc,show 2*C*2=4*C by omega]
    exact u
  have col (v : Nat) : 20^J*tally (fun i => Reject d j k h0 T i v) (2^d) ≤ R :=
    TimedSchedule.rejected d j J k 1 h w T W V (fun _ => 2^d+v)
      large margin gap g start cut depth time cap size size2
  obtain ⟨i,hi,v,hv,p,q,a,b⟩ := PairRetention.existsScaled (2^d) (20^J) R
    (fun i => P (2^d+i)) (Reject d j k h0 T) (fun v _ _ => col v) many
  obtain ⟨ne,e⟩ := transfer (by unfold h0;omega : h0≤j) a b
  exact ⟨i,hi,v,hv,ne,p,q,e⟩

end TimedPair
