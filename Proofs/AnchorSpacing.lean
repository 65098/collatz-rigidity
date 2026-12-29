import Proofs.OrbitAnchor
import SummitLift

namespace AnchorSpacing
open OrbitAnchor

theorem bounds {D p : Nat} (l : p≤D) :
    factor D p ≤ 3^D ∧ 3^D < 2*factor D p := by
  have e : 3^(D-p)*3^p = 3^D := by rw [← Nat.pow_add,Nat.sub_add_cancel l]
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_self_le
      (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3) : 0<3^p)))) (Nat.le_of_eq e)
  · have u := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=3^p))
      (Nat.pow_pos (by decide : 0<3) : 0<3^(D-p))
    rw [e,Nat.pow_succ',Nat.mul_left_comm _ 2] at u
    exact u

private theorem ordered {D p q : Nat} (r : q≤D) (h : p<q) :
    factor D p ≠ factor D q := by
  intro e
  unfold factor at e
  rw [show D-p=D-q+(q-p) by omega,Nat.pow_add,Nat.mul_assoc] at e
  have u := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) e
  apply SummitLift.powUnit ((3^q).log2)
  rw [← u,show q-p=q-p-1+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod_right]

theorem distinct {D p q : Nat} (l : p≤D) (r : q≤D) (ne : p≠q) :
    factor D p ≠ factor D q := by
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact ordered r h
  · exact Ne.symm (ordered l h)

theorem separate {D x a b : Nat} (big : 4*3^D≤x) (h : a<b) (cap : b≤3^D) :
    a*(x+2)<b*(x-1) := by
  have u := Nat.mul_le_mul_right x h
  rw [Nat.succ_mul] at u
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one]
  omega

end AnchorSpacing
