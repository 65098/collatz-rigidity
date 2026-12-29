-- Lean 4.30.0-rc2. Same output band, arbitrary compatible source shells.
import IslandPortCycle
import GuardClockReuse
namespace IslandPortReuse
open IslandPortPhase IslandPortCharge IslandRestart IslandLadder IslandPortTower
open IslandLadderLog CrossScale Clock24 Real Classical IslandPortStamp GuardClockReuse
theorem common {h k K d x i j y z r : ℕ} (a : d+7*k≤h) (o : k≤K) (m : 2^(7*K)≤2*y) (n : 2^(7*K)≤2*z) (p : 3≤k)
    (b : 6*h≤2^k)  (u : i≤6*h) (v : j≤6*h)
    (e : Cell h k d r 0 y i x) (f : Cell h k d r 1 z j x) :
    Stamp K y z ((i:ℤ)-j) ((odds (x+1) j:ℤ)-odds x i) := by
  have t := IslandPortPhase.fit (by omega) (by omega) b e f
  have q := size e.2.2.1
  have w := size f.2.2.1
  simp only [Nat.add_zero] at q
  constructor
  · have u1 := Competition.oddsBound x i
    have v1 := Competition.oddsBound (x+1) j
    have : (6:ℤ)*h≤2^K := by exact_mod_cast (b.trans (Nat.pow_le_pow_right (by decide) o))
    rw [abs_le];omega
  have h1 : ((6:ℝ)*k+2)*2^(3*K)≤(2:ℝ)^(7*K)/4 := by
    have j1 : 6*k+2≤2^k := by omega
    have j2 := Nat.mul_le_mul_right (2^(3*K)) j1
    have j3 := Nat.mul_le_mul_right 4 j2
    rw [← pow_add,show (4:ℕ)=2^2 by decide,← pow_add] at j3
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (j3.trans (Nat.pow_le_pow_right (by decide) (by omega : k+3*K+2≤7*K)))
  have s : (1:ℝ)/2≤factor (d+k) x i j := by
    unfold factor;rw [le_div_iff₀ (by linarith)];linarith
  have y1 : (2:ℝ)^(7*K)≤2*y := by exact_mod_cast m
  have z1 : (2:ℝ)^(7*K)≤2*z := by exact_mod_cast n
  have yp : (0:ℝ)<y := by linarith [show (0:ℝ)<2^(7*K) by positivity]
  have zp : (0:ℝ)<z := by linarith [show (0:ℝ)<2^(7*K) by positivity]
  have g := err (by positivity : (0:ℝ)<2^(3*K)) zp (by nlinarith : 0<factor (d+k) x i j*y)
    (by linarith : (6*k+2:ℝ)*2^(3*K)≤z) (by nlinarith) t
  rw [log_mul (by linarith) yp.ne',logged] at g
  rw [sub_add_eq_sub_sub,sub_right_comm] at g
  exact g

theorem label {h n y z : ℕ} (a : Fits h n) (e : Edge h n y z) :
    ∃ u v, Stamp (n/7) y z u v := by
  have g := location a e
  obtain ⟨x,_,_,⟨i,p,l⟩,⟨j,q,r⟩,_⟩ := e
  have t := a.2.1
  have w := a.2.2
  have s := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7*(n/7)≤n)
  exact ⟨_,_,common (by omega) (by omega) (s.trans g.1.1) (s.trans g.2.1)
    (by unfold step;omega) a.1.2 p q l r⟩
#print axioms label
end IslandPortReuse
