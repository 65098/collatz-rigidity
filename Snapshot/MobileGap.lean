-- Lean 4.19.0. Requires MobileSuffix.lean.
import MobileSuffix
namespace MobileGap
open MobileSuffix CrossScale Clock24 FloorVisits InverseExit OddCharge ChargeLanding

theorem height {x n q B : Nat} (k : odds x n=q)
    (h : ∀ i<n, B<run x i) (small : 2*q≤3*B+4) :
    3^q*x≤2^n*run x n ∧ 2^n*run x n≤2*(3^q*x) := by
  have p := ChargeLanding.early x n B (fun j l _ => h j l)
  rw [k] at p
  have s := Nat.mul_le_mul_right (top x n) small
  rw [Nat.mul_assoc] at s
  have m := Nat.mul_le_mul_left 2 p
  rw [Nat.mul_left_comm] at m
  have r := Nat.le_of_mul_le_mul_left (Nat.le_trans m s) (show 0<3*B+4 by omega)
  have g := ForkCollision.lossEq x n
  rw [k] at g
  unfold top at g r
  omega

theorem window {y j k z v i t q : Nat} (p : Cut y j z i) (r : Cut y k v t)
    (l : k≤j) (e : odds y t=odds y i+q) (small : 2*q≤3*2^k+4) :
    i≤t ∧ j-k≤t-i ∧
    3^q*2^j<2*(2^(t-i)*2^k) ∧ 2^(t-i)*2^k<4*(3^q*2^j) := by
  have g : i≤t := by
    apply Nat.le_of_not_gt
    intro u
    have a := p.2.2.2 t u
    rw [r.2.1] at a
    exact Nat.not_le_of_gt a (Nat.le_trans r.2.2.1 (Nat.pow_le_pow_right (by decide) l))
  have h := splitOdds y i (t-i)
  rw [Nat.add_sub_of_le g,p.2.1,e] at h
  have s : ∀ a<t-i, 2^k<run z a := by
    intro a u
    rw [← p.2.1,← shifted]
    exact r.2.2.2 _ (by omega)
  obtain ⟨w,b⟩ := height (Nat.add_left_cancel h.symm) s small
  rw [← p.2.1,← shifted,Nat.add_sub_of_le g,r.2.1,p.2.1] at w b
  have a := Nat.mul_lt_mul_of_pos_left (band p).2 (Nat.pow_pos (by decide : 0<3) (n:=q))
  have c := Nat.mul_le_mul_left (3^q) (band p).1
  have f := Nat.mul_lt_mul_of_pos_left (band r).2 (Nat.pow_pos (by decide : 0<2) (n:=t-i))
  have d := Nat.mul_le_mul_left (2^(t-i)) (band r).1
  rw [Nat.mul_left_comm] at a f
  have o := Nat.le_mul_of_pos_left (2^j) (Nat.pow_pos (by decide : 0<3) (n:=q))
  have m : j-k≤t-i := by
    apply Nat.le_of_not_gt
    intro u
    have n := Nat.pow_le_pow_right (by decide : 0<2) (show t-i+k+1≤j by omega)
    rw [Nat.pow_succ,Nat.pow_add] at n
    omega
  exact ⟨g,m,by omega,by omega⟩

def Window (j k q n : Nat) := 3^q*2^j<2*(2^n*2^k) ∧ 2^n*2^k<4*(3^q*2^j)
theorem width {j k q n m : Nat} (p : Window j k q n) (r : Window j k q m) :
    m<n+3 := by
  apply Nat.lt_of_not_ge
  intro h
  have g := Nat.mul_le_mul_right (2^k) (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_add, Nat.mul_right_comm,show 2^3=8 by decide] at g
  unfold Window at *
  omega

theorem moving {y a j k z v i t P Q : Nat}
    (p : RootCut y a P j z i) (r : RootCut y a Q k v t)
    (l : k≤j) (small : 2*(P-Q)≤3*2^k+4) :
    Q≤P ∧ odds z (t-i)=P-Q ∧ j-k≤t-i ∧ Window j k (P-Q) (t-i) := by
  obtain ⟨m,w,g⟩ := joinRoot p
  obtain ⟨n,b,h⟩ := joinRoot r
  have u := (lowUnique w b).1
  subst n
  have s : i≤t := by
    apply Nat.le_of_not_gt
    intro q
    have e := p.1.2.2.2 t q
    rw [r.1.2.1] at e
    exact Nat.not_le_of_gt e (Nat.le_trans r.1.2.2.1 (Nat.pow_le_pow_right (by decide) l))
  have f := splitOdds y i (t-i)
  rw [Nat.add_sub_of_le s,p.1.2.1] at f
  have d := window p.1 r.1 l (q:=P-Q) (by omega) small
  exact ⟨by omega,by omega,d.2.1,d.2.2⟩
#print axioms width
#print axioms moving
end MobileGap
