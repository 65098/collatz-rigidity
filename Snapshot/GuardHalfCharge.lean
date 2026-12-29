-- Lean 4.19 / 4.30-rc2. Two short alternative predecessors.
import GuardSummit
namespace GuardHalfCharge
open CrossScale Clock24 StableEntry GuardSummit FloorRoot GuardSwitch

theorem half {b k j q : Nat} (e : 2^(j+2)*b+1=3^(k+2)*q) :
    ∃ y, y+1=2^k*(3*q) ∧ y%3≠0 ∧ run y (k+2+j)=b := by
  have p : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at e;omega
    omega
  have pos := Nat.mul_pos (Nat.two_pow_pos k) (by omega : 0<3*q)
  let y := 2^k*(3*q)-1
  have g : y+1=2^k*(3*q) := by unfold y;omega
  have t := RiseClock.climb g
  have s : 2^(j+2)*b=4*(2^j*b) := by rw [Nat.pow_add,Nat.mul_comm (2^j),Nat.mul_assoc]
  rw [s,Nat.pow_succ',Nat.pow_succ 3 k,Nat.mul_assoc 3,Nat.mul_assoc (3^k)] at e
  have z : 3*(run y k+1)=4*(2^j*b)+1 := by rw [t];omega
  have w : run y (k+2)=2^j*b := by
    rw [run,run,T,T];split <;> split <;> omega
  refine ⟨y,g,?_,by rw [shifted,w,PrimitiveRoots.halve]⟩
  rw [Nat.mul_left_comm] at g;omega

theorem third {b k j q : Nat} (e : 2^(j+2)*b+1=3^(k+2)*q) :
    ∃ x, x+1=2^(k+1)*q ∧ run x (k+2+j+1)=b := by
  obtain ⟨y,g,_,v⟩ := half e
  let x := 2^(k+1)*q-1
  rw [Nat.mul_left_comm] at g
  have a : x+1=2^(k+1)*q := by unfold x;rw [Nat.pow_succ',Nat.mul_assoc];omega
  have h : run x 1=y := by
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    change T x=y;unfold T;split <;> omega
  exact ⟨x,a,by rw [Nat.add_comm,shifted,h,v]⟩

theorem sharp {a b k j q : Nat} (e : 2^(j+2)*b+1=3^(k+2)*q)
    (g : ∀ y i, y%3≠0 → run y i=b → a≤y) :
    2*(a+1)≤2^(k+1)*(3*q) ∧
    ((2^(k+1)*q)%3≠1 → 3*(a+1)≤2^(k+1)*(3*q)) := by
  obtain ⟨y,l,u,h⟩ := half e
  have t := g _ _ u h
  constructor
  · rw [Nat.pow_succ',Nat.mul_assoc,← l];omega
  · intro w
    obtain ⟨x,p,v⟩ := third e
    have := g _ _ (by omega : x%3≠0) v
    rw [Nat.mul_left_comm,← p];omega

theorem cost {a b k j : Nat} (p : 3^(k+2) ∣ 2^(j+2)*b+1)
    (g : ∀ y i, y%3≠0 → run y i=b → a≤y) :
    3^(k+1)*(a+1)≤2^k*(2^(j+2)*b+1) := by
  obtain ⟨q,e⟩ := p
  obtain ⟨y,h,u,r⟩ := half e
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (g _ _ u r)))
  rw [Nat.succ_eq_add_one,h,Nat.mul_left_comm,e,Nat.pow_succ 3 (k+1),Nat.mul_assoc (3^(k+1))];exact Nat.le_refl _

theorem orbit {a k j t : Nat} (g : Guard a a)
    (p : 3^(k+2) ∣ 2^(j+2)*run a t+1) :
    3^(k+1)*(a+1)≤2^k*(2^(j+2)*run a t+1) := cost p (g t)

theorem lower {a k j : Nat} (g : Guard a a)
    (p : 3^(k+2) ∣ 2^(j+2)*a+1) : 31*(k+1)<53*(j+1) := by
  have v : 3^(k+1)≤2^(k+(j+2)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    apply Nat.le_trans (cost p (g 0))
    rw [Nat.succ_eq_add_one,Nat.pow_add 2 k (j+2),Nat.mul_assoc,Nat.mul_add (2^(j+2)),Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (Nat.two_pow_pos _))
  have h := Nat.pow_lt_pow_left (by decide : (2:Nat)^84<3^53) (by omega : k+1≠0)
  have l := Nat.pow_le_pow_left v 53
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 53] at h
  rw [← Nat.pow_mul,← Nat.pow_mul] at l
  have r := Nat.lt_of_not_ge fun b => Nat.not_lt_of_ge (Nat.pow_le_pow_right
    (by decide : 0<2) b) (Nat.lt_of_lt_of_le h l)
  omega

-- Any violation at a future site still above a must be sought in a finite
-- window of both parameters. No bound on the forward time is used.
theorem window {a b k j : Nat} (hi : a≤b)
    (p : 3^(k+2) ∣ 2^(j+2)*b+1)
    (w : 2^k*(2^(j+2)*b+1)<3^(k+1)*(a+1)) :
    k+1≤a.log2 ∧ 5*j+2<3*k := by
  obtain ⟨q,e⟩ := p
  obtain ⟨y,f,u,h⟩ := half e
  have v : 2^k*(2^(j+2)*b+1)=3^(k+1)*(y+1) := by
    rw [f,Nat.mul_left_comm (3^(k+1)),e,Nat.pow_succ 3 (k+1),Nat.mul_assoc (3^(k+1))]
  rw [v] at w
  have z := Nat.lt_of_mul_lt_mul_left w
  have pos : 0<q := by
    by_cases t : q=0
    · rw [t] at f;simp at f
    omega
  have r := Nat.mul_le_mul_left (2^k) (by omega : 2≤3*q)
  have l : k+1≤a.log2 := (Nat.le_log2 (by omega : a≠0)).mpr (by rw [Nat.pow_succ];omega)
  have g : 2^(k+(j+2))<3^(k+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a)
    rw [Nat.pow_add,Nat.mul_assoc]
    have t := Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul_left (2^(j+2)) hi)
    have i := Nat.mul_le_mul_left (3^(k+1)) (by omega : y+1≤a)
    rw [Nat.mul_add, Nat.mul_one] at v
    have := Nat.two_pow_pos k
    omega
  have s := Nat.pow_lt_pow_left g (by decide : 5≠0)
  rw [← Nat.pow_mul] at s
  have t : (3^(k+1))^5≤2^(8*(k+1)) := by
    rw [← Nat.pow_mul,Nat.mul_comm (k+1),Nat.pow_mul,Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (by decide) _
  have d := Nat.lt_of_not_ge fun f => Nat.not_lt_of_ge
    (Nat.pow_le_pow_right (by decide : 0<2) f) (Nat.lt_of_lt_of_le s t)
  omega
#print axioms half
#print axioms sharp
#print axioms orbit
#print axioms lower
#print axioms window
end GuardHalfCharge

namespace GuardHalfCharge
open GuardSummit CrossScale
theorem before {a N : Nat} (g : Strong a N) {t j k : Nat} (l : t≤N)
    (p : 3^(k+2) ∣ 2^(j+2)*run a t+1) :
    3^(k+1)*(a+1)≤2^k*(2^(j+2)*run a t+1) :=
  cost p (fun y i u v => Nat.le_of_not_gt fun b => g t l y b u i v)
#print axioms before
end GuardHalfCharge
