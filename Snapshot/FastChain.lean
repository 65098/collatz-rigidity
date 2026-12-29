-- Lean 4.19.0. Requires TimelyJoint. Reuses its entire budget without extra losses.
import TimelyJoint
namespace FastChain
open TimelyJoint JointDelay DelayChain DelayBarrier MobileSuffix SharedTrace
open CrossScale Clock24 FloorVisits OddCharge WordCover Classical ChargeLanding

-- 2^19 <= 3^12. Grouping twelve odd steps improves the height loss.
theorem safe {z h J p i : Nat} (margin : 9*J≤8*p) (lo : 2^(h+8*p+22)≤z)
    (u : ¬Thin J (3*p) z) (g : i≤27*p) : 2^h≤run z i := by
  let b := i/9
  have e : b≤3*p := by unfold b;omega
  have q : i+h≤19*(odds z i/12)+(h+8*p+22) := by
    by_cases a : J≤b
    · have f : 4*b<odds z (9*b) := Nat.lt_of_not_ge fun r => u ⟨b,e,a,r⟩
      have r := splitOdds z (9*b) (i-9*b)
      rw [Nat.add_sub_of_le (by unfold b;omega)] at r
      unfold b at *
      omega
    · unfold b at *;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^i from Nat.pow_pos (by decide))
  rw [← Nat.pow_add]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) q)
  rw [Nat.pow_add,Nat.pow_mul]
  apply Nat.le_trans _ (ordered z i)
  apply Nat.mul_le_mul _ lo
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 2^19≤3^12) _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def height (j p m : Nat) := j+m*(8*p+24)
theorem both {D j J k T i z t p : Nat} (ok : ¬Loss D j J k T i)
    (margin : 9*J≤8*p) (block : 3*p≤k) (low : Landing (2^j) (2^D+i) z t)
    (time : t≤T) (m : Nat) (big : height j p m<D) :
    ∃ y r, Landing (2^(height j p m)) (2^D+i) y r ∧ r+m*(27*p+1)≤t ∧
      odds (2^D+i) r+m*(12*p+1)≤odds (2^D+i) t := by
  induction m with
  | zero => exact ⟨z,t,by simpa [height] using low,by simp,by simp⟩
  | succ m ih =>
    let a := height j p m
    let b := height j p (m+1)
    have gap : b=a+8*p+24 := by unfold a b height;rw [Nat.succ_mul];omega
    have ja : j≤a := Nat.le_add_right _ _
    change b<D at big
    obtain ⟨v,s,w,l,c⟩ := ih (by change a<D;omega)
    obtain ⟨y,r,x,q⟩ := earlier w (Nat.pow_le_pow_right (by decide) (show a≤b by omega))
    have high := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤D by omega)
    rw [Nat.pow_succ] at high
    have : 0<2^b := Nat.pow_pos (by decide)
    have B := (band (y:=2^D+i) (j:=b) ⟨by omega,q⟩).2
    have y0 : 2^(a+1+8*p+22)≤y := by
      rw [gap,show a+8*p+24=a+1+8*p+22+1 by omega,Nat.pow_succ] at B
      omega
    have u : ¬Thin J (3*p) y := by
      rintro ⟨d,h,g,f⟩
      exact ok ⟨b,big,by omega,.inl ⟨y,⟨r,by omega,q⟩,d,by omega,g,f⟩⟩
    have L : r+27*p<s := by
      apply Nat.lt_of_not_ge
      intro no
      have h := safe margin y0 u (i:=s-r) (by omega)
      rw [← q.1,← shifted,Nat.add_sub_of_le x,w.1,Nat.pow_succ] at h
      have e : v≤2^a := w.2.1
      have : 0<2^a := Nat.pow_pos (by decide)
      omega
    have G : 12*p<odds y (27*p) := by
      apply Nat.lt_of_not_ge
      intro e
      exact u ⟨3*p,by omega,by omega,by rw [show 9*(3*p)=27*p by omega];omega⟩
    have e := splitOdds (2^D+i) r (s-r)
    rw [Nat.add_sub_of_le x,q.1] at e
    have f := splitOdds y (27*p) (s-r-27*p)
    rw [Nat.add_sub_of_le (by omega)] at f
    exact ⟨y,r,q,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩

theorem avoid {P : Nat → Prop} {D j J k M h0 T i p : Nat} {U : Nat → Nat}
    (q : Strong P D j J k M h0 T U i) (margin : 9*J≤8*p) (block : 3*p≤k)
    (m : Nat) (big : height j p m<D) :
    ∃ y r z t, Landing (2^(height j p m)) (2^D+i) y r ∧
      Landing (2^j) (2^D+i) z t ∧ t≤T ∧ r+m*(27*p+1)≤t ∧
      odds (2^D+i) r+m*(12*p+1)≤odds (2^D+i) t ∧
      ∀ b≤r+m*(27*p+1)+9*k, ¬Trace M U (run (2^D+i) b) := by
  obtain ⟨⟨_,f,_,z,t,s,a⟩,v⟩ := q
  obtain ⟨y,r,h,e,g⟩ := both v margin block a s m big
  exact ⟨y,r,z,t,h,a,s,e,g,fun b l u => f ⟨z,t,a,b,by omega,u⟩⟩
#print axioms safe
#print axioms both
#print axioms avoid
end FastChain
