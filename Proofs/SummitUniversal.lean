import SummitFlex
import SummitGap
import RiseClock

namespace SummitUniversal
open Clock24 CrossScale FloorRoot StableEntry GuardSwitch

/-- Start in one of the two parity classes before ternary refinement. -/
theorem lift {a : Nat} (u : a%3≠0) (k : Nat) :
    ∃ j, 3^(k+1) ∣ 2^j*a+1 := by
  obtain ⟨l,r⟩ : ∃ l : Nat, (2^l*a)%3=2 := by
    by_cases h : a%3=2
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by rw [Nat.pow_one];omega⟩
  have b : SummitFlex.Fits (2^l*a) 0 0 0 := by
    refine ⟨(2^l*a+1)/3,?_⟩
    rw [Nat.pow_zero,Nat.mul_one,Nat.pow_one];omega
  obtain ⟨t,_,q,e⟩ := SummitFlex.more (by omega) b k
  refine ⟨t+l,q,?_⟩
  rw [Nat.zero_add, Nat.zero_add] at e
  rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (2^t),e]

def source (k q : Nat) := 2^k*(3*q)-1

theorem route {a k j q : Nat} (e : 2^j*a+1=3^(k+1)*q) :
    0<q ∧ source k q%3≠0 ∧ source k q+1=2^k*(3*q) ∧
    3^k*(3*q)-1=2^j*a ∧ run (source k q) k=2^j*a ∧
    run (source k q) (k+j)=a := by
  have p : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at e;omega
    · omega
  have pos : 0<2^k*(3*q) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have v : source k q+1=2^k*(3*q) := by unfold source;omega
  have u : source k q%3≠0 := by rw [Nat.mul_left_comm] at v;omega
  rw [Nat.pow_succ,Nat.mul_assoc] at e
  have hit : run (source k q) k=2^j*a := by have := RiseClock.climb v;omega
  exact ⟨p,u,v,by omega,hit,by rw [shifted,hit,PrimitiveRoots.halve]⟩

theorem universal {a : Nat} (u : a%3≠0) (k : Nat) :
    ∃ j q, 2^j*a+1=3^(k+1)*q ∧ source k q%3≠0 ∧
      run (source k q) k=3^k*(3*q)-1 ∧ run (source k q) (k+j)=a := by
  obtain ⟨j,q,e⟩ := lift u k
  obtain ⟨_,v,_,z,h,p⟩ := route e
  exact ⟨j,q,e,v,h.trans z.symm,p⟩

theorem cost {a j k : Nat} (c : Check a (k+j)) (p : 3^(k+1) ∣ 2^j*a+1) :
    3^k*(a+1) ≤ 2^k*(2^j*a+1) := by
  obtain ⟨q,e⟩ := p
  obtain ⟨_,u,v,_,_,h⟩ := route e
  have low : a≤source k q := Nat.le_of_not_gt fun l =>
    c _ l u _ (Nat.le_refl _) 0 (Nat.zero_le _) h
  apply Nat.le_trans (Nat.mul_le_mul_left (3^k) (Nat.succ_le_succ low))
  rw [Nat.succ_eq_add_one,v,Nat.mul_left_comm,e,Nat.pow_succ,Nat.mul_assoc (3^k)]
  exact Nat.le_refl _

theorem guarded {a j k : Nat} (g : Guard a a) (p : 3^(k+1) ∣ 2^j*a+1) :
    3^k*(a+1) ≤ 2^k*(2^j*a+1) :=
  cost (pass.mp g _) p

theorem powerBound {a j k : Nat} (c : Check a (k+j)) (p : 3^(k+1) ∣ 2^j*a+1) :
    3^k ≤ 2^(k+j) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  apply Nat.le_trans (cost c p)
  rw [Nat.succ_eq_add_one,Nat.pow_add,Nat.mul_assoc,Nat.mul_add (2^j),Nat.mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (Nat.two_pow_pos j))

/-- The strict rational lower bound follows from 2^84 < 3^53. -/
theorem lower {a j k : Nat} (pos : 0<k) (c : Check a (k+j))
    (p : 3^(k+1) ∣ 2^j*a+1) : 31*k < 53*j := by
  have h := Nat.pow_lt_pow_left (by decide : (2:Nat)^84<3^53) (Nat.ne_of_gt pos)
  have l := Nat.pow_le_pow_left (powerBound c p) 53
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 53] at h
  rw [← Nat.pow_mul,← Nat.pow_mul] at l
  have r := SummitGap.exp (by decide) (Nat.lt_of_lt_of_le h l)
  omega

theorem necessary {a j k : Nat} (g : Guard a a) (pos : 0<k)
    (p : 3^(k+1) ∣ 2^j*a+1) : 31*k < 53*j :=
  lower pos (pass.mp g _) p

theorem reject {a j k : Nat} (pos : 0<k) (p : 3^(k+1) ∣ 2^j*a+1)
    (small : 53*j≤31*k) : ¬Check a (k+j) :=
  fun c => Nat.not_lt_of_ge small (lower pos c p)

end SummitUniversal
