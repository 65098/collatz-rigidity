import ChargeLanding
namespace LandingSpread
open OddCharge Clock24 CrossScale ChargeSeparation
theorem crossLanding (x y z w i j k l : Nat)
    (landing : run x i * run w l = run y j * run z k)
    (clock : i+l=j+k) (count : odds x i+odds w l=odds y j+odds z k) :
    base x i * base w l * (y*z) ≤ top x i * top w l * (x*w) := by
  have e : (3^(odds x i)*3^(odds w l))*(y*z) = base y j*base z k := by
    rw [← Nat.pow_add,count,Nat.pow_add]; unfold base; ac_rfl
  have t : top x i * top w l = top y j * top z k := by
    unfold top
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_add,clock,landing,Nat.pow_add]
    ac_rfl
  calc
    _ = ((3^(odds x i)*3^(odds w l))*(y*z))*(x*w) := by unfold base; ac_rfl
    _ ≤ _ := by
      rw [e,t]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (ordered y j) (ordered z k))

theorem landingSeparation (x h d i j k l : Nat)
    (landing : run x i * run (x+d+h) l = run (x+h) j * run (x+d) k)
    (clock : i+l=j+k)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k) :
    top x i * top (x+d+h) l * (h*d) ≤
      (loss x i * top (x+d+h) l + top x i * loss (x+d+h) l) * ((x+h)*(x+d)) := by
  have g := crossLanding x (x+h) (x+d) (x+d+h) i j k l landing clock count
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

theorem landingWidth (x h d i j k l R : Nat)
    (landing : run x i * run (x+d+h) l = run (x+h) j * run (x+d) k)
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
  have t := Nat.mul_le_mul_left R (landingSeparation x h d i j k l landing clock count)
  rw [← Nat.mul_assoc R (_ + _)] at t
  have r := Nat.le_trans t (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_left_comm R, Nat.mul_assoc 2,Nat.mul_left_comm 2] at r
  exact Nat.le_of_mul_le_mul_left r (Nat.mul_pos (pos x i hx) (pos _ l (by omega)))


#print axioms crossLanding
#print axioms landingSeparation
#print axioms landingWidth
end LandingSpread

namespace LandingSpread
open OddCharge Clock24 CrossScale ChargeSeparation ChargeLanding

theorem alignAux (x y z w i j k l : Nat)
    (landing : run x i * run w l = run y j * run z k)
    (count : odds x i + odds w l = odds y j + odds z k)
    (geom : 3*(y*z) ≤ 4*(x*w)) (hx : 0<x) (hw : 0<w)
    (cy : 8*loss y j ≤ top y j) (cz : 8*loss z k ≤ top z k) : j+k ≤ i+l := by
  have e : 3*(base y j * base z k) ≤ 4*(base x i * base w l) := by
    unfold base
    rw [Nat.mul_mul_mul_comm (3^_) y,Nat.mul_mul_mul_comm (3^_) x,
      ← Nat.pow_add,← Nat.pow_add,count,Nat.mul_left_comm 3,Nat.mul_left_comm 4]
    exact Nat.mul_le_mul_left _ geom
  have yy := ordered y j
  have zz := ordered z k
  unfold loss at cy cz
  have f := Nat.mul_le_mul (show 7*top y j ≤ 8*base y j by omega)
    (show 7*top z k ≤ 8*base z k by omega)
  rw [Nat.mul_mul_mul_comm 7,Nat.mul_mul_mul_comm 8] at f
  have g := Nat.mul_le_mul (ordered x i) (ordered w l)
  have p := Nat.mul_pos (pos x i hx) (pos w l hw)
  by_cases c : j+k ≤ i+l
  · exact c
  have h : 2*(top x i*top w l) ≤ top y j*top z k := by
    unfold top
    rw [Nat.mul_mul_mul_comm (2^_) (run x i),Nat.mul_mul_mul_comm (2^_) (run y j),
      ← Nat.pow_add,← Nat.pow_add,landing,← Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (show i+l+1 ≤ j+k by omega))
  omega

theorem align (x h d i j k l : Nat)
    (landing : run x i * run (x+d+h) l = run (x+h) j * run (x+d) k)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k)
    (hx : 0<x) (hh : h≤x) (hd : d≤x)
    (cx : 8*loss x i ≤ top x i) (cy : 8*loss (x+h) j ≤ top (x+h) j)
    (cz : 8*loss (x+d) k ≤ top (x+d) k) (cw : 8*loss (x+d+h) l ≤ top (x+d+h) l) :
    i+l=j+k := by
  have e : (x+h)*(x+d) = x*(x+d+h)+h*d := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm h x];omega
  have f : 3*(h*d) ≤ x*(x+d+h) := by
    have a := Nat.mul_le_mul hh hd
    have b := Nat.mul_le_mul_right d hh
    have c := Nat.mul_le_mul_left h hd
    rw [Nat.mul_comm h x] at c
    rw [Nat.mul_add,Nat.mul_add];omega
  exact Nat.le_antisymm
    (alignAux _ _ _ _ _ _ _ _ landing.symm count.symm (by omega) (by omega) (by omega) cx cw)
    (alignAux _ _ _ _ _ _ _ _ landing count (by omega) hx (by omega) cy cz)

#print axioms align
end LandingSpread

namespace LandingSpread
open OddCharge Clock24 CrossScale ChargeSeparation ChargeLanding

def Prefix (x i M L : Nat) :=
  odds x i ≤ L ∧ ∀ j < i, active x j → M < run x j

theorem small (x i M L R : Nat) (h : Prefix x i M L) (cap : R*L ≤ 3*M+4) :
    R*loss x i ≤ top x i := by
  by_cases e : odds x i = 0
  · have g := early x i M h.2
    rw [e,Nat.zero_mul] at g
    have m := Nat.mul_le_mul_right (loss x i) (show 1 ≤ 3*M+4 by omega)
    rw [Nat.one_mul] at m
    rw [show loss x i=0 by omega,Nat.mul_zero]
    omega
  have a := Nat.mul_le_mul_left R h.1
  have b := Nat.mul_le_mul_right (loss x i) (Nat.le_trans a cap)
  rw [Nat.mul_assoc,Nat.mul_left_comm] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b (early x i M h.2)) (by omega)

theorem highSpread (x h d i j k l M L R : Nat)
    (landing : run x i * run (x+d+h) l = run (x+h) j * run (x+d) k)
    (count : odds x i+odds (x+d+h) l=odds (x+h) j+odds (x+d) k)
    (hx : 0<x) (hh : h≤x) (hd : d≤x)
    (px : Prefix x i M L) (py : Prefix (x+h) j M L)
    (pz : Prefix (x+d) k M L) (pw : Prefix (x+d+h) l M L)
    (r : 8 ≤ R) (cap : R*L ≤ 3*M+4) :
    R*(h*d) ≤ 2*((x+h)*(x+d)) := by
  have h8 := Nat.le_trans (Nat.mul_le_mul_right L r) cap
  have e := align _ _ _ _ _ _ _ landing count hx hh hd (small _ _ _ _ _ px h8)
    (small _ _ _ _ _ py h8) (small _ _ _ _ _ pz h8) (small _ _ _ _ _ pw h8)
  exact landingWidth _ _ _ _ _ _ _ _ landing e count hx
    (small _ _ _ _ _ px cap) (small _ _ _ _ _ pw cap)

theorem affineWidth (x A D w N R : Nat)
    (posA : 0 < A) (bound : R*(A*D*(A*w)) ≤ 2*((x+A*D)*(x+A*w)))
    (p : x+A*D ≤ A*(4*N)) (q : x+A*w ≤ A*(4*N)) :
    R*(D*w) ≤ 32*(N*N) := by
  have e := Nat.le_trans bound (Nat.mul_le_mul_left 2 (Nat.mul_le_mul p q))
  rw [Nat.mul_mul_mul_comm A D,Nat.mul_left_comm R,
      Nat.mul_mul_mul_comm A (4*N), Nat.mul_left_comm 2,
      Nat.mul_mul_mul_comm 4,← Nat.mul_assoc 2 (4*4)] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.mul_pos posA posA)
#print axioms small
#print axioms highSpread
#print axioms affineWidth
end LandingSpread
