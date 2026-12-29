import OddCharge
namespace ChargeSeparation
open OddCharge Clock24 CrossScale

def factor (i v : Nat) := 2^i * 3^v

theorem pos (x i : Nat) (h : 0 < x) : 0 < top x i :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) h) (ordered x i)

theorem arm (x y i j : Nat) (meet : run x i = run y j) :
    base x i * (factor i (odds y j) * y) ≤ top x i * (factor j (odds x i)*x) := by
  calc
    _ = base y j * (factor i (odds x i)*x) := by unfold base factor; ac_rfl
    _ ≤ top y j * (factor i (odds x i)*x) := Nat.mul_le_mul_right _ (ordered y j)
    _ = _ := by unfold top factor; rw [meet]; ac_rfl

-- Two certificates with identical time differences and odd-count differences.
theorem crossBound (x y z w i j k l : Nat)
    (p : run x i = run y j) (q : run z k = run w l)
    (clock : i+l=j+k) (count : odds x i+odds w l=odds y j+odds z k) :
    base x i * base w l * (y*z) ≤ top x i * top w l * (x*w) := by
  let U := factor i (odds y j) * factor l (odds z k)
  have up : 0 < U := by
    unfold U factor
    repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide
  have eq : factor j (odds x i) * factor k (odds w l) = U := by
    unfold U factor
    rw [Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_add,count,← clock,
        Nat.mul_mul_mul_comm (2^i),← Nat.pow_add,← Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right _ up
  calc
    _ = (base x i * (factor i (odds y j)*y)) * (base w l*(factor l (odds z k)*z)) := by
      unfold U; ac_rfl
    _ ≤ (top x i * (factor j (odds x i)*x)) * (top w l*(factor k (odds w l)*w)) :=
      Nat.mul_le_mul (arm x y i j p) (arm w z l k q.symm)
    _ = _ := by rw [← eq]; ac_rfl

theorem separation (x h d i j k l : Nat)
    (p : run x i = run (x+h) j) (q : run (x+d) k = run (x+d+h) l)
    (clock : i+l=j+k)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k) :
    top x i * top (x+d+h) l * (h*d) ≤
      (loss x i * top (x+d+h) l + top x i * loss (x+d+h) l) * ((x+h)*(x+d)) := by
  have g := crossBound _ _ _ _ _ _ _ _ p q clock count
  have eq : (x+h)*(x+d) = x*(x+d+h)+h*d := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm h x];omega
  have diff (a b c d : Nat) (ha : b ≤ a) (hc : d ≤ c) :
      a*c ≤ b*d+((a-b)*c+a*(c-d)) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    have m := Nat.mul_le_mul_right c ha
    have n := Nat.mul_le_mul_left a hc
    have u := Nat.mul_le_mul_right d ha
    have v := Nat.mul_le_mul_left b hc
    have r := Nat.mul_le_mul_left (a-b) hc
    rw [Nat.sub_mul,Nat.sub_mul] at r
    omega
  have e := Nat.mul_le_mul_right ((x+h)*(x+d)) (diff _ _ _ _ (ordered x i) (ordered (x+d+h) l))
  rw [Nat.add_mul (base x i * _)] at e
  have e' := Nat.le_trans e (Nat.add_le_add_right g _)
  rw [eq,Nat.mul_add] at e'
  rw [eq]
  unfold loss
  exact Nat.le_of_add_le_add_left e'

#print axioms crossBound
#print axioms separation
end ChargeSeparation

namespace ChargeSeparation
open OddCharge Clock24 CrossScale
-- At a meeting the ratio of the two residue products is U*y / (V*x).
theorem ratio (x y i j : Nat) (meet : run x i = run y j) :
    top x i * base y j * (factor j (odds x i) * x) =
    base x i * top y j * (factor i (odds y j) * y) := by
  unfold top base factor
  rw [meet]
  ac_rfl

theorem oneSided (x y i j : Nat)
    (meet : run x i = run y j) :
    let A := factor i (odds y j) * y
    let B := factor j (odds x i) * x
    (A-B)*top x i ≤ loss x i * A := by
  intro A B
  have e : base x i * A ≤ top x i * B := arm _ _ _ _ meet
  have a := Nat.mul_le_mul_right A (ordered x i)
  unfold loss
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm A (top x i),Nat.mul_comm B (top x i)]
  omega

theorem directional (x h d U V : Nat) :
    let A := U*(x+h)
    let B := V*x
    let C := V*(x+d)
    let D := U*(x+d+h)
    (U*V)*(h*d) ≤ (A-B)*C + A*(C-D) := by
  intro A B C D
  have e : A*C = B*D + U*V*(h*d) := by
    have g : (x+h)*(x+d)=x*(x+d+h)+h*d := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm h x]
      omega
    unfold A B C D
    rw [Nat.mul_mul_mul_comm,g,Nat.mul_add]
    ac_rfl
  have m := Nat.mul_le_mul_right C (show A ≤ B+(A-B) by omega)
  have n := Nat.mul_le_mul_left B (show C ≤ D+(C-D) by omega)
  rw [Nat.add_mul] at m
  rw [Nat.mul_add] at n
  by_cases t : B ≤ A
  · have r := Nat.mul_le_mul_right (C-D) t; omega
  · have z := Nat.mul_le_mul_right D (show A ≤ B by omega)
    have p := Nat.mul_le_mul_left A (show C ≤ D+(C-D) by omega)
    rw [Nat.mul_add] at p
    omega
end ChargeSeparation

namespace ChargeSeparation
open OddCharge Clock24 CrossScale
theorem width (x h d i j k l R : Nat)
    (p : run x i = run (x+h) j) (q : run (x+d) k = run (x+d+h) l)
    (clock : i+l=j+k)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k)
    (hx : 0 < x)
    (cheap : R*loss x i ≤ top x i)
    (cheap' : R*loss (x+d+h) l ≤ top (x+d+h) l) :
    R*(h*d) ≤ 2*((x+h)*(x+d)) := by
  have a := Nat.mul_le_mul_right (top (x+d+h) l) cheap
  have b := Nat.mul_le_mul_left (top x i) cheap'
  rw [Nat.mul_assoc] at a
  rw [Nat.mul_left_comm] at b
  have c := Nat.add_le_add a b
  rw [← Nat.mul_add,← Nat.two_mul] at c
  have t := Nat.mul_le_mul_left R (separation x h d i j k l p q clock count)
  rw [← Nat.mul_assoc R (_ + _)] at t
  have r := Nat.le_trans t (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_left_comm R, Nat.mul_assoc 2,Nat.mul_left_comm 2] at r
  exact Nat.le_of_mul_le_mul_left r (Nat.mul_pos (pos x i hx) (pos _ l (by omega)))

-- In a group of 2r ordered starts, pair extremes. Lower bounds are
-- (2r-1), (2r-3), ..., 1 in units of h. Also valid for 2r+1 starts.
theorem sumCost (h : Nat) (cost : Nat → Nat) (r : Nat)
    (g : ∀ i < r, h*(2*i+1) ≤ cost i) : h*(r*r) ≤ bill cost r := by
  induction r with
  | zero => simp [bill]
  | succ r ih =>
    have a := ih fun i t => g i (by omega)
    have b := g r (by omega)
    rw [bill,show (r+1)*(r+1)=r*r+(2*r+1) by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul];omega, Nat.mul_add]
    exact Nat.add_le_add a b

#print axioms ratio
#print axioms oneSided
#print axioms directional
#print axioms width
#print axioms sumCost
end ChargeSeparation
