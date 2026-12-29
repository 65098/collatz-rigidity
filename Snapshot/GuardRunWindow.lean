-- Lean 4.19 / 4.30-rc2. A finite window for the two-run test.
import GuardTwoRuns
namespace GuardRunWindow
open GuardTwoRuns CrossScale Clock24 GuardSwitch StableEntry GuardSegment

-- One segment gives strict growth of the height by at most a factor 2^h.
theorem grow {a h q : Nat} (l : 2^h*q≤a) (u : 0<q) :
    h≤a.log2 ∧ 3^h*q≤2^h*a := by
  have v := Nat.le_trans (Nat.le_mul_of_pos_right _ u) l
  have b := Nat.two_pow_pos h
  have p : 3^h≤2^h*2^h := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨(Nat.le_log2 (by omega : a≠0)).mpr v,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right q p)
  rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ l

theorem window {a b h s k j q : Nat} (e : Eqn b h s k j q)
    (l : 2^h*q≤a) (p : 0<a) (v : a≤b) :
    h≤a.log2 ∧ s+k≤a.log2+h+1 ∧ s+j≤h+k ∧ h+s+(k+j)≤6*a.log2+2 := by
  obtain ⟨x,r,t⟩ := link e
  have vp : 0<x := by
    by_cases g : x=0
    · rw [g] at r;simp at r
    omega
  have qp : 0<q := by
    by_cases g : q=0
    · rw [g] at t;simp at t
    omega
  obtain ⟨f,z⟩ := grow l qp
  have y := Nat.mul_pos (Nat.two_pow_pos j) (show 0<b by omega)
  have pos : 1≤2^k*x-1 := by
    by_cases g : k=0
    · rw [g,Nat.pow_zero,Nat.one_mul] at r ⊢;omega
    have w := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k)
    have := Nat.le_mul_of_pos_right (2^k) vp;omega
  have w : 2^(s+k)*x≤2^(h+1)*a := by
    have z0 : 2^k*x≤2*(2^k*x-1) := by omega
    have m := Nat.mul_le_mul_left (2^s) z0
    rw [← Nat.mul_assoc,Nat.mul_left_comm (2^s) 2] at m
    rw [Nat.pow_add,Nat.pow_succ',Nat.mul_assoc 2]
    omega
  have b0 : s+k≤a.log2+h+1 := by
    have w0 := Nat.le_trans (Nat.le_mul_of_pos_right (2^(s+k)) vp) w
    have g := Nat.lt_of_le_of_lt w0
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=a)) (Nat.two_pow_pos (h+1)))
    rw [← Nat.pow_add] at g
    have := Nat.lt_of_not_ge fun l => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) l) g
    omega
  have b1 : s+j≤h+k := by
    have z1 : 3^k≤2^k*2^k := by
      rw [← Nat.mul_pow];exact Nat.pow_le_pow_left (by decide) _
    have z2 := Nat.mul_le_mul_left (2^s) (Nat.mul_le_mul_right x z1)
    rw [← r,Nat.mul_assoc (2^k),Nat.mul_left_comm (2^s) (2^k),← Nat.mul_assoc (2^s),← Nat.pow_add] at z2
    have z3 := Nat.le_trans z2 (Nat.mul_le_mul_left (2^k) w)
    have z4 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left (2^j) v)) (Nat.two_pow_pos s)) z3
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add] at z4
    have z5 := Nat.lt_of_mul_lt_mul_right z4
    have := Nat.lt_of_not_ge fun l => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) l) z5
    omega
  exact ⟨f,b0,b1,by omega⟩
#print axioms window
end GuardRunWindow

namespace GuardRunWindow
open GuardTwoRuns

theorem power (h q : Nat) : (3^h*q)^5≤2^(3*h)*(2^h*q)^5 := by
  rw [Nat.mul_pow,Nat.mul_pow (2^h),← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_mul,
    ← Nat.pow_add,show 3*h+h*5=8*h by omega,Nat.mul_comm h 5,Nat.pow_mul,Nat.pow_mul 2 8]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem tight {a b h s k j q : Nat} (e : Eqn b h s k j q)
    (l : 2^h*q≤a) (p : 0<a) (v : a≤b) :
    5*(s+k)≤5*a.log2+3*h+9 ∧ 5*(s+j)≤3*(h+k)+4 ∧
    25*(h+s+(k+j))≤104*a.log2+92 := by
  obtain ⟨x,r,t⟩ := link e
  have f := (window e l p v).1
  have pos : 0<x := by
    by_cases w : x=0
    · rw [w] at r;simp at r
    omega
  have y : 1≤2^k*x-1 := by
    by_cases g : k=0
    · have := Nat.mul_pos (Nat.two_pow_pos j) (by omega : 0<b)
      rw [g,Nat.pow_zero,Nat.one_mul] at r ⊢;omega
    have w := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k)
    have := Nat.le_mul_of_pos_right (2^k) pos;omega
  have w : (2^s)^5*(2^k*x)^5≤2^(5+3*h)*a^5 := by
    have u := Nat.mul_le_mul_left (2^s) (by omega : 2^k*x≤2*(2^k*x-1))
    rw [Nat.mul_left_comm (2^s) 2] at u
    have z := Nat.pow_le_pow_left (by omega : 2^s*(2^k*x)≤2*(3^h*q)) 5
    rw [Nat.mul_pow,Nat.mul_pow 2] at z
    rw [Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans z (Nat.mul_le_mul_left _ (Nat.le_trans (power h q)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 5))))
  have exp {i j : Nat} (b : 2^i<2^j) : i<j :=
    Nat.lt_of_not_ge fun m => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) m) b
  have b0 : 5*(s+k)≤5*a.log2+3*h+9 := by
    have g := Nat.lt_of_le_of_lt w (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=a)) (by decide : 5≠0)) (Nat.two_pow_pos _))
    rw [← Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_mul 2 (a.log2+1),← Nat.pow_add] at g
    have u := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_right (2^(s+k)) pos) 5) g
    rw [← Nat.pow_mul] at u
    have := exp u;omega
  have b1 : 5*(s+j)≤3*(h+k)+4 := by
    have z := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left (2^j) v)) (Nat.two_pow_pos s)
    rw [Nat.succ_eq_add_one,r,← Nat.mul_assoc,← Nat.pow_add] at z
    have u := Nat.pow_lt_pow_left z (by decide : 5≠0)
    rw [Nat.mul_pow,Nat.mul_pow (2^s),← Nat.pow_mul 2 (s+j)] at u
    have g := Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left _ (power k x))
    rw [Nat.mul_left_comm ((2^s)^5) (2^(3*k))] at g
    have b := Nat.lt_of_lt_of_le g (Nat.mul_le_mul_left _ w)
    rw [← Nat.mul_assoc,← Nat.pow_add] at b
    have := exp (Nat.lt_of_mul_lt_mul_right b);omega
  exact ⟨b0,b1,by omega⟩
#print axioms tight
end GuardRunWindow
