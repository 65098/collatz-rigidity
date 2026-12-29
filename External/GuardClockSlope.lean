-- Lean 4.30-rc2. Deterministic, before any summable deletions.
import GuardArmFilter
import Proofs.ClockSpread
namespace GuardClockSlope
open Clock24 CrossScale AdjacentRectangle

def Regular (h x i : ℕ) :=
  i≤2*odds x i+2*(h/128) ∧ 2*odds x i≤ i+2*(h/128)

def width (h : ℕ) := h-22*(h/128)-2

theorem scale {p i e g : ℕ} (l : 2*(i+g)≤3*p+2*e) : 2^i*2^g≤3^p*2^e := by
  apply Nat.le_of_not_gt
  intro n
  have f := Nat.pow_lt_pow_left n (by decide : 2≠0)
  rw [← pow_add,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm p 2,pow_mul 3] at f
  have u := Nat.mul_le_mul_right (2^(e*2)) (Nat.pow_le_pow_left (by decide : 2^3≤3^2) p)
  rw [← pow_mul,← pow_add] at u
  exact Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide) (by omega : (i+g)*2≤3*p+e*2)).trans u) f

theorem room {h i x : ℕ} (a : 128≤h) (l : i≤h+h/128) (r : Regular h x i) :
    2^i≤2^odds x i*2^width h ∧ 2^i*2^(h/2)≤3^odds x i*2^width h := by
  unfold Regular at r
  unfold width
  rw [← pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),scale (by omega)⟩

theorem approx {x y b i h : ℕ} (l : b≤x) (u : x≤b+1) (a : 128≤h)
    (v : i≤h+h/128) (r : Regular h x i)
    (p : y≤run x i+2^(h/2)) :
    2^i*y≤3^odds x i*(b+(2^width h+1+2^width h)) := by
  obtain ⟨f,g⟩ := room a v r
  have m := (box x i b _ l u f).2
  rw [← add_assoc b,mul_add]
  have z := Nat.mul_le_mul_left (2^i) p
  rw [mul_add] at z
  exact z.trans (Nat.add_le_add m g)

theorem forcing {p q d b W : ℕ} (d0 : 1≤d) (l : W<b)
    (z : 2^d*(3^q*b)≤3^p*(b+W)) : 5*d+8*q<8*p+5 := by
  by_contra! a
  have e : 2*3^p≤2^d*3^q := by
    by_cases w : p≤q
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) d0)
        (Nat.pow_le_pow_right (by decide) w)
    have m : 3^(p-q)≤2^(d-1) := by
      by_contra! t
      have g := Nat.pow_lt_pow_left t (by decide : 5≠0)
      rw [← pow_mul,← pow_mul,mul_comm (p-q) 5,pow_mul 3] at g
      have u := Nat.pow_le_pow_left (by decide : 3^5≤2^8) (p-q)
      rw [← pow_mul 2] at u
      exact Nat.not_lt_of_ge (u.trans (Nat.pow_le_pow_right (by decide) (by omega))) g
    calc
      _ = 2*(3^(p-q)*3^q) := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ 2*(2^(d-1)*3^q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ m)
      _ = _ := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel d0]
  have c := Nat.mul_le_mul_right b e
  rw [mul_assoc,mul_assoc (2^d)] at c
  have g := Nat.mul_lt_mul_of_pos_left (by omega : b+W<2*b) (Nat.pow_pos (by decide : 0<3) (n:=p))
  rw [mul_left_comm (3^p) 2] at g
  exact Nat.not_lt_of_ge (c.trans z) g

theorem spread {x y b j d h : ℕ} (a : 128≤h) (w : 2^h≤b)
    (l : b≤x) (u : x≤b+1) (v : b≤y) (f : y≤b+1)
    (z : j+d≤h+h/128) (p : Regular h x (j+d)) (q : Regular h y j)
    (m : ClockSpread.gap (run x (j+d)) (run y j) ≤ 2^(h/2)) : d=0 := by
  unfold ClockSpread.gap at m
  let W := 2^width h+1+2^width h
  have ew : W<2^(width h+2) := by
    unfold W;rw [pow_add];have := Nat.two_pow_pos (width h);omega
  have yb := (box y j b _ v f (room a (by omega) q).1).1
  have xb := (box x (j+d) b _ l u (room a z p).1).1
  have s := approx l u a z p (by omega : run y j≤run x (j+d)+2^(h/2))
  have t := approx v f a (by omega) q (by omega : run x (j+d)≤run y j+2^(h/2))
  rw [add_comm j d,pow_add,mul_assoc,add_comm d j] at s
  have g : 2^d*(3^odds y j*b)≤3^odds x (j+d)*(b+W) :=
    (Nat.mul_le_mul_left _ yb).trans s
  have k : 3^odds x (j+d)*b≤2^d*(3^odds y j*(b+W)) := by
    apply xb.trans
    rw [pow_add,mul_comm (2^j),mul_assoc]
    exact Nat.mul_le_mul_left _ t
  by_contra n
  have e := forcing (by omega : 1≤d) (ew.trans_le ((Nat.pow_le_pow_right (by decide)
    (by unfold width;omega : width h+2≤h)).trans w)) g
  unfold Regular at p q
  have bnd := Nat.mul_lt_mul_of_pos_left ew (Nat.two_pow_pos d)
  rw [← pow_add] at bnd
  exact n (powers (bnd.trans_le ((Nat.pow_le_pow_right (by decide)
    (by unfold width;omega : d+(width h+2)≤h)).trans w)) k g).1

#print axioms spread
end GuardClockSlope
