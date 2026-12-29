-- Lean 4.30.0-rc2. Coordinates in a common dyadic band.
import IslandPortPhase
import IslandPortTower
namespace IslandPortStamp
open IslandPortPhase IslandPortCharge IslandRestart IslandLadder IslandPortTower
open IslandLadderLog CrossScale Clock24 Real Classical

def Stamp (k y z : ℕ) (u v : ℤ) :=
  |v|≤(2:ℤ)^k ∧
  |(log z-log y)-((u:ℝ)*log 2+v*log 3)|≤1/(2:ℝ)^(3*k)

theorem err {a b E M : ℝ} (p : 0<M) (u : 0<a) (v : 0<b)
    (l : E*M≤a) (r : E*M≤b) (t : |a-b|≤E) :
    |log a-log b|≤1/M := by
  have f {x y : ℝ} (q : 0<x) (s : 0<y) (z : E*M≤y) (g : x-y≤E) :
      log x-log y≤1/M := by
    rw [← log_div q.ne' s.ne']
    apply (log_le_sub_one_of_pos (div_pos q s)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ s,add_mul,one_mul,← sub_le_iff_le_add,div_mul_eq_mul_div,
      one_mul,le_div_iff₀ p]
    exact (mul_le_mul_of_nonneg_right g p.le).trans z
  exact abs_le.mpr ⟨by linarith [f v u l (by linarith [(abs_le.mp t).1])],
    f u v r (abs_le.mp t).2⟩

theorem logged (D x i j : ℕ) :
    log (factor D x i j) = (((i:ℤ)-j:ℤ):ℝ)*log 2+
      (((odds (x+1) j:ℤ)-odds x i:ℤ):ℝ)*log 3 := by
  unfold factor scale
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow];push_cast;ring

theorem low {h k d x i y : ℕ} (a : d+8*k=h) (l : 2^h≤x)
    (f : First (d+k) x i) (e : run x i=y) : 2^(7*k)≤2*y := by
  have w := (Nat.mul_le_mul_left (3^odds x i) l).trans
    ((OddCharge.ordered x i).trans (Nat.mul_le_mul_right (run x i) (before f)))
  rw [e,show h=d+k+7*k by omega,pow_add 2 (d+k)] at w
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x i*2^(d+k))
  rw [← mul_assoc] at w
  exact w.trans (le_of_eq (by ring))

theorem stamp {h k d x i j y z r : ℕ} (a : d+8*k=h) (p : 3≤k)
    (b : 6*h≤2^k) (l : 2^h≤x) (u : i≤6*h) (v : j≤6*h)
    (e : Cell h k d r 0 y i x) (f : Cell h k d r 1 z j x) :
    Stamp k y z ((i:ℤ)-j) ((odds (x+1) j:ℤ)-odds x i) := by
  have t := IslandPortPhase.fit (by omega) (by omega) b e f
  have m := low a l e.2.2.1 e.2.2.2
  have n := low a (show 2^h≤x+1 by omega) f.2.2.1 f.2.2.2
  have q := size e.2.2.1
  have w := size f.2.2.1
  simp only [Nat.add_zero] at q
  constructor
  · have u1 := Competition.oddsBound x i
    have v1 := Competition.oddsBound (x+1) j
    have : (6:ℤ)*h≤2^k := by exact_mod_cast b
    rw [abs_le];omega
  have h1 : ((6:ℝ)*k+2)*2^(3*k)≤(2:ℝ)^(7*k)/4 := by
    have j1 : 6*k+2≤2^k := by omega
    have j2 := Nat.mul_le_mul_right (2^(3*k)) j1
    have j3 := Nat.mul_le_mul_right 4 j2
    rw [← pow_add,show (4:ℕ)=2^2 by decide,← pow_add] at j3
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (j3.trans (Nat.pow_le_pow_right (by decide) (by omega : k+3*k+2≤7*k)))
  have s : (1:ℝ)/2≤factor (d+k) x i j := by
    unfold factor;rw [le_div_iff₀ (by linarith)];linarith
  have y1 : (2:ℝ)^(7*k)≤2*y := by exact_mod_cast m
  have z1 : (2:ℝ)^(7*k)≤2*z := by exact_mod_cast n
  have yp : (0:ℝ)<y := by linarith [show (0:ℝ)<2^(7*k) by positivity]
  have zp : (0:ℝ)<z := by linarith [show (0:ℝ)<2^(7*k) by positivity]
  have g := err (by positivity : (0:ℝ)<2^(3*k)) zp (by nlinarith : 0<factor (d+k) x i j*y)
    (by linarith : (6*k+2:ℝ)*2^(3*k)≤z) (by nlinarith) t
  rw [log_mul (by linarith) yp.ne',logged] at g
  rw [sub_add_eq_sub_sub,sub_right_comm] at g
  exact g

theorem actual {h y z : ℕ} (a : Ready h) (g : RealEdge h y z) :
    ∃ u v, Stamp (step h) y z u v := by
  obtain ⟨x,_,s,⟨i,p,l⟩,⟨j,q,r⟩,_⟩ := g
  have d : depth h+8*step h=h := by unfold depth;have := a.1;omega
  exact ⟨_,_,stamp d (by unfold step;omega) a.2 s.1.1 p q l r⟩
#print axioms actual
end IslandPortStamp
