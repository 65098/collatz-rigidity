-- Lean 4.30-rc2. Does not depend on the implementation of the restart.
import GuardClockExit
import IslandRestart
namespace GuardClockTrack
open GuardClockSlope IslandRestart AdjacentRectangle CrossScale Clock24 ChargeLanding GuardArmLayers

def Track (k x : ℕ) := ∀ i≤14*k, 2*odds x i≤ i+k/4 ∧ i≤2*odds x i+k/4

theorem compare {p d n : ℕ} (v : 3^p*2^d≤2^n) : 11*p+7*d≤7*n := by
  have a := Nat.pow_le_pow_left v 7
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm p,pow_mul 3] at a
  have w := (Nat.mul_le_mul_right (2^(d*7))
    (Nat.pow_le_pow_left (by decide : 2^11≤3^7) p)).trans a
  rw [← pow_mul,← pow_add] at w
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w
  omega

theorem margin {x k i : ℕ} (u : 16≤k) (p : Track k x) (l : i≤14*k) :
    2^i < 3^odds x i*2^(7*k/2) := by
  by_contra! e
  have := compare e
  have := p i l
  omega

theorem poly (k : ℕ) (u : 16≤k) : 14*k+1≤2^(2*k) := by
  induction k,u using Nat.le_induction with
  | base => decide
  | succ k u ih => rw [Nat.mul_succ 2,pow_add];omega

def width (k : ℕ) := 2^(7*k/2+2*k+1)

theorem estimate {k i x b y : ℕ} (u : 16≤k) (l : i≤14*k) (p : Track k x)
    (c : x≤b+1) (v : y≤run x i+2^(2*k)) :
    2^i*y≤3^odds x i*(b+width k) := by
  have a := IslandRestart.box (x:=x) (d:=7*k/2) (t:=i)
    (fun j m => not_le_of_gt (margin u p (by omega : j≤14*k)))
  have f := Nat.mul_le_mul_right (2^(2*k)) (margin u p l).le
  rw [mul_assoc] at f
  apply le_trans (Nat.mul_le_mul_left _ v)
  rw [mul_add]
  apply le_trans (Nat.add_le_add a f)
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  have z := Nat.mul_le_mul_left (2^(7*k/2)) ((by omega : i+1≤14*k+1).trans (poly k u))
  rw [mul_add,mul_one,mul_comm _ i] at z
  unfold width
  rw [pow_succ,pow_add]
  have := Nat.two_pow_pos (7*k/2)
  omega

theorem clocks {x y b j d k : ℕ} (u : 16≤k) (l : 2^(8*k)≤b)
    (a : b≤x) (c : x≤b+1) (e : b≤y) (f : y≤b+1)
    (p : Track k x) (q : Track k y) (z : j+d≤14*k)
    (m : ClockSpread.gap (run x (j+d)) (run y j) ≤ 2^(2*k)) : d=0 := by
  unfold ClockSpread.gap at m
  have s := estimate u z p c (by omega : run y j≤run x (j+d)+2^(2*k))
  have t := estimate u (by omega : j≤14*k) q f (by omega : run x (j+d)≤run y j+2^(2*k))
  have yb := (Nat.mul_le_mul_left _ e).trans (OddCharge.ordered y j)
  have xb := (Nat.mul_le_mul_left _ a).trans (OddCharge.ordered x (j+d))
  unfold OddCharge.top at yb xb
  rw [add_comm j d,pow_add,mul_assoc,add_comm d j] at s
  have g : 2^d*(3^odds y j*b)≤3^odds x (j+d)*(b+width k) :=
    (Nat.mul_le_mul_left _ yb).trans s
  have r : 3^odds x (j+d)*b≤2^d*(3^odds y j*(b+width k)) := by
    apply xb.trans
    rw [pow_add,mul_comm (2^j),mul_assoc]
    exact Nat.mul_le_mul_left _ t
  by_contra n
  have w := forcing (by omega : 1≤d)
    ((pow_lt_pow_right₀ (by decide : 1<2) (by omega : 7*k/2+2*k+1<8*k)).trans_le l) g
  have := p _ z
  have := q j (by omega)
  have bnd : 2^d*width k<b := by
    unfold width;rw [← pow_add]
    exact (pow_lt_pow_right₀ (by decide : 1<2) (by omega)).trans_le l
  exact n (powers bnd r g).1

theorem delay {x h k T : ℕ} (b : 8*k≤h) (l : 2^h≤x)
    (p : Track k x) (f : Test T x) : 56*h+605*k≤56*(T+1) := by
  have w := (Nat.mul_le_mul_left _ l).trans
    ((OddCharge.ordered x T).trans (Nat.mul_le_mul_left _ f.1))
  rw [← pow_succ] at w
  have a := compare w
  have r : 14*k≤T := by
    by_contra! e
    have := p T e.le
    omega
  have := p (14*k) le_rfl
  have v := splitOdds x (14*k) (T-14*k)
  rw [Nat.add_sub_of_le r] at v;omega

#print axioms delay
#print axioms clocks
end GuardClockTrack
