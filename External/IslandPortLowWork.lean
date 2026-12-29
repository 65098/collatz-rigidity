-- Lean 4.30.0-rc2. A lower bound in odd steps, no deadline on the future visit.
import IslandPortOddFloor
import ForestTurnShare
namespace IslandPortLowWork
open IslandLadder IslandRestart IslandPortOddFloor IslandLadderMass CrossScale Clock24 OddCharge
open GuardRunStack Classical
noncomputable section

theorem low {h x t d b : ℕ} (p : 2^h≤x) (g : run x t≤2^b) (a : d+b≤h) :
    Hit d x t := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
  rw [mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2) a).trans p)).trans
    ((ordered x t).trans (Nat.mul_le_mul_left _ g))

theorem sharp {x d k t u : ℕ} (p : First d x t) (q : First (d+k) x u) :
    5*u ≤ 5*(t+k+1)+8*(odds x u-odds x t) := by
  have m := mono (x:=x) (StripClock.first_le p q (by omega))
  let a := odds x u-odds x t
  have r : 2^u ≤ 2^(t+k+1)*3^a := by
    apply (before q).trans
    rw [pow_add 2 d,show 3^odds x u=3^odds x t*3^a by rw [← pow_add,Nat.add_sub_of_le m]]
    calc
      _ = 3^odds x t*2^d*2^k*2*3^a := by ring
      _ ≤ 2^t*2^k*2*3^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ p.1))
      _ = _ := by rw [pow_succ 2 (t+k),pow_add 2 t]
  have v := Nat.pow_le_pow_left r 5
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm a,pow_mul 3] at v
  have z := v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) a))
  rw [← pow_mul (2:ℕ) 8,← pow_add] at z
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
  unfold a at *;omega

theorem work {h x t n b k : ℕ} (H : 2^24≤h) (p : 2^h≤x) (g : ¬exceptional h x)
    (l : t≤2*h+1) (a : k≤1142) (r : 900*(h/2048)+k*(h/2048)+b≤h)
    (v : run (run x t) n≤2^b) :
    1810*(k*(h/2048)) ≤ 800*odds (run x t) n + 2400*k+500 := by
  obtain ⟨u,f,q,w⟩ := ladder g 900 (by omega)
  have c := Nat.mul_le_mul_right (h/2048) a
  obtain ⟨z,e,_,m⟩ := advanceMany g f q k (by omega)
  rw [← shifted] at v
  have b0 := low p v r
  have z0 : z≤t+n := le_of_not_gt fun j => e.2 _ j b0
  have o := mono (x:=x) z0
  rw [ChargeLanding.splitOdds] at o
  have j := mono (x:=x) (show t≤u by omega)
  have := sharp f e
  omega

theorem far {h x t n : ℕ} (H : 2^24≤h) (p : 2^h≤x) (g : ¬exceptional h x)
    (l : t≤2*h+1) (v : run (run x t) n≤2^(h/10)) :
    h < odds (run x t) n := by
  have := work H p g l (by decide : 936≤1142) (by omega) v
  omega
#print axioms far
end
end IslandPortLowWork
