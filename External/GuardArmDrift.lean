-- Lean 4.30-rc2. Explicit drift including the nontrivial-cycle case.
import GuardArmFilter
namespace GuardArmDrift
open GateTest WordCover CrossScale Clock24 ChargeLanding

def First (x n : ℕ) := run x n=1 ∧ ∀ i, run x i=1 → n≤ i

theorem small (x : ℕ) (l : 0<x) (u : x<32) : Converges x := by
  have c1 : Converges 1 := ⟨0,rfl⟩
  have c2 : Converges 2 := (reach 2 1).mpr c1
  have c4 : Converges 4 := (reach 4 1).mpr c2
  have c8 : Converges 8 := (reach 8 1).mpr c4
  have c5 : Converges 5 := (reach 5 1).mpr c8
  have c3 : Converges 3 := (reach 3 1).mpr c5
  have c6 : Converges 6 := (reach 6 1).mpr c3
  have c10 : Converges 10 := (reach 10 1).mpr c5
  have c20 : Converges 20 := (reach 20 1).mpr c10
  have c13 : Converges 13 := (reach 13 1).mpr c20
  have c26 : Converges 26 := (reach 26 1).mpr c13
  have c17 : Converges 17 := (reach 17 1).mpr c26
  have c11 : Converges 11 := (reach 11 1).mpr c17
  have c7 : Converges 7 := (reach 7 1).mpr c11
  have c14 : Converges 14 := (reach 14 1).mpr c7
  have c9 : Converges 9 := (reach 9 1).mpr c14
  have c12 : Converges 12 := (reach 12 1).mpr c6
  have c40 : Converges 40 := (reach 40 1).mpr c20
  have c80 : Converges 80 := (reach 80 1).mpr c40
  have c53 : Converges 53 := (reach 53 1).mpr c80
  have c35 : Converges 35 := (reach 35 1).mpr c53
  have c23 : Converges 23 := (reach 23 1).mpr c35
  have c15 : Converges 15 := (reach 15 1).mpr c23
  have c16 : Converges 16 := (reach 16 1).mpr c8
  have c18 : Converges 18 := (reach 18 1).mpr c9
  have c22 : Converges 22 := (reach 22 1).mpr c11
  have c44 : Converges 44 := (reach 44 1).mpr c22
  have c29 : Converges 29 := (reach 29 1).mpr c44
  have c19 : Converges 19 := (reach 19 1).mpr c29
  have c32 : Converges 32 := (reach 32 1).mpr c16
  have c21 : Converges 21 := (reach 21 1).mpr c32
  have c24 : Converges 24 := (reach 24 1).mpr c12
  have c38 : Converges 38 := (reach 38 1).mpr c19
  have c25 : Converges 25 := (reach 25 1).mpr c38
  have c46 : Converges 46 := (reach 46 1).mpr c23
  have c92 : Converges 92 := (reach 92 1).mpr c46
  have c61 : Converges 61 := (reach 61 1).mpr c92
  have c122 : Converges 122 := (reach 122 1).mpr c61
  have c244 : Converges 244 := (reach 244 1).mpr c122
  have c488 : Converges 488 := (reach 488 1).mpr c244
  have c325 : Converges 325 := (reach 325 1).mpr c488
  have c650 : Converges 650 := (reach 650 1).mpr c325
  have c433 : Converges 433 := (reach 433 1).mpr c650
  have c866 : Converges 866 := (reach 866 1).mpr c433
  have c577 : Converges 577 := (reach 577 1).mpr c866
  have c1154 : Converges 1154 := (reach 1154 1).mpr c577
  have c2308 : Converges 2308 := (reach 2308 1).mpr c1154
  have c4616 : Converges 4616 := (reach 4616 1).mpr c2308
  have c3077 : Converges 3077 := (reach 3077 1).mpr c4616
  have c2051 : Converges 2051 := (reach 2051 1).mpr c3077
  have c1367 : Converges 1367 := (reach 1367 1).mpr c2051
  have c911 : Converges 911 := (reach 911 1).mpr c1367
  have c1822 : Converges 1822 := (reach 1822 1).mpr c911
  have c3644 : Converges 3644 := (reach 3644 1).mpr c1822
  have c2429 : Converges 2429 := (reach 2429 1).mpr c3644
  have c1619 : Converges 1619 := (reach 1619 1).mpr c2429
  have c1079 : Converges 1079 := (reach 1079 1).mpr c1619
  have c719 : Converges 719 := (reach 719 1).mpr c1079
  have c479 : Converges 479 := (reach 479 1).mpr c719
  have c319 : Converges 319 := (reach 319 1).mpr c479
  have c638 : Converges 638 := (reach 638 1).mpr c319
  have c425 : Converges 425 := (reach 425 1).mpr c638
  have c283 : Converges 283 := (reach 283 1).mpr c425
  have c566 : Converges 566 := (reach 566 1).mpr c283
  have c377 : Converges 377 := (reach 377 1).mpr c566
  have c251 : Converges 251 := (reach 251 1).mpr c377
  have c167 : Converges 167 := (reach 167 1).mpr c251
  have c334 : Converges 334 := (reach 334 1).mpr c167
  have c668 : Converges 668 := (reach 668 1).mpr c334
  have c445 : Converges 445 := (reach 445 1).mpr c668
  have c890 : Converges 890 := (reach 890 1).mpr c445
  have c593 : Converges 593 := (reach 593 1).mpr c890
  have c395 : Converges 395 := (reach 395 1).mpr c593
  have c263 : Converges 263 := (reach 263 1).mpr c395
  have c175 : Converges 175 := (reach 175 1).mpr c263
  have c350 : Converges 350 := (reach 350 1).mpr c175
  have c233 : Converges 233 := (reach 233 1).mpr c350
  have c155 : Converges 155 := (reach 155 1).mpr c233
  have c103 : Converges 103 := (reach 103 1).mpr c155
  have c206 : Converges 206 := (reach 206 1).mpr c103
  have c137 : Converges 137 := (reach 137 1).mpr c206
  have c91 : Converges 91 := (reach 91 1).mpr c137
  have c182 : Converges 182 := (reach 182 1).mpr c91
  have c121 : Converges 121 := (reach 121 1).mpr c182
  have c242 : Converges 242 := (reach 242 1).mpr c121
  have c161 : Converges 161 := (reach 161 1).mpr c242
  have c107 : Converges 107 := (reach 107 1).mpr c161
  have c71 : Converges 71 := (reach 71 1).mpr c107
  have c47 : Converges 47 := (reach 47 1).mpr c71
  have c31 : Converges 31 := (reach 31 1).mpr c47
  have c62 : Converges 62 := (reach 62 1).mpr c31
  have c41 : Converges 41 := (reach 41 1).mpr c62
  have c27 : Converges 27 := (reach 27 1).mpr c41
  have c28 : Converges 28 := (reach 28 1).mpr c14
  have c30 : Converges 30 := (reach 30 1).mpr c15
  have z : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 ∨ x=19 ∨ x=20 ∨ x=21 ∨ x=22 ∨ x=23 ∨ x=24 ∨ x=25 ∨ x=26 ∨ x=27 ∨ x=28 ∨ x=29 ∨ x=30 ∨ x=31 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31

theorem floor {y : ℕ} (p : 0<y) (q : ¬Converges y) (i : ℕ) : 32≤run y i := by
  exact Nat.le_of_not_gt fun l => q ((reach y i).mpr (small _ (GateTest.pos y i p) l))

theorem growth {y : ℕ} (p : 0<y) (q : ¬Converges y) (i : ℕ) :
    (2^i*run y i)^5 ≤ 2^(8*odds y i)*y^5 := by
  induction i with
  | zero => simp [run,odds]
  | succ i ih =>
    have l := floor p q i
    rw [odds,run,pow_succ 2 i,mul_assoc]
    by_cases e : run y i%2=0
    · rw [e,add_zero,show 2*T (run y i)=run y i by unfold T;rw [if_pos e];omega]
      exact ih
    rw [show run y i%2=1 by omega,Nat.mul_succ,pow_add 2 (8*odds y i),mul_comm _ (2^8),mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    have a : 32*(2*T (run y i))≤97*run y i := by unfold T;rw [if_neg e];omega
    have b := Nat.mul_le_mul_left (2^i) a
    rw [mul_left_comm (2^i) 32,mul_left_comm (2^i) 97] at b
    have c := Nat.pow_le_pow_left b 5
    rw [mul_pow,mul_pow 97] at c
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32^5)
    rw [← mul_assoc (32^5) (2^8)]
    exact c.trans (Nat.mul_le_mul_right _ (by decide : 97^5≤32^5*2^8))

theorem lower {y h : ℕ} (p : 0<y) (q : ¬Converges y) (b : y≤2^(h+1)) (i : ℕ) :
    5*(i+5)≤8*odds y i+5*(h+1) := by
  have v := (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^i) (floor p q i)) 5).trans
    ((growth p q i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 5)))
  rw [show 32=2^5 by decide,← pow_add,← pow_mul,← pow_mul,← pow_add] at v
  have := Nat.le_of_not_gt fun l => Nat.not_lt_of_ge v (pow_lt_pow_right₀ (by decide) l)
  omega

theorem upper {x n h : ℕ} (l : 2^h≤x) (e : run x n=1) :
    19*odds x n+12*h≤12*n := by
  have v := (Nat.mul_le_mul_left _ l).trans (OddCharge.ordered x n)
  unfold OddCharge.top at v
  rw [e,mul_one] at v
  have a := Nat.pow_le_pow_left v 12
  rw [mul_pow,← pow_mul 3,mul_comm (odds x n),pow_mul 3,← pow_mul 2 h,← pow_mul 2 n] at a
  have g := (Nat.mul_le_mul_right (2^(h*12))
    (Nat.pow_le_pow_left (by decide : 2^19≤3^12) (odds x n))).trans a
  rw [← pow_mul,← pow_add] at g
  have := Nat.le_of_not_gt fun l => Nat.not_lt_of_ge g (pow_lt_pow_right₀ (by decide) l)
  omega

theorem tail (d : ℕ) : 2*odds 1 d≤d+1 := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d a _ =>
    rw [show d+2=2+d by omega,splitOdds,show run 1 2=1 by rfl,show odds 1 2=1 by rfl]
    omega

theorem drift {x y h n : ℕ} (l : 2^h≤x) (b : y≤2^(h+1)) (p : 0<y)
    (q : ¬Converges y) (e : run x n=1) (d : ℕ) :
    152*odds x (n+d)+19*d+h+304 ≤152*odds y (n+d)+n := by
  rw [splitOdds,e]
  have := tail d
  have := upper l e
  have := lower p q b (n+d)
  omega

#print axioms drift
end GuardArmDrift
