-- Lean 4.30.0-rc2
import IslandRestartClock
namespace IslandRestartMass
open IslandRestart IslandRestartClock GuardClockWall GuardClockTail CrossScale Clock24
open Classical WordCover PrimitiveRoots Real GuardRunStack
noncomputable section
def F (H : ℕ) (P : ℕ → Prop) : ℝ := tally P (2^H)/(2:ℝ)^H
def loss (k : ℕ) := 2*(6*(k:ℝ)+1)^2
theorem move (k H : ℕ) (v : 6*k≤H) (P : ℕ → Prop) :
    F (H+k) (Lost k (6*k) P) ≤ loss k*F (H+1) P := by
  have z : 6*k≤2^H := v.trans (Nat.lt_two_pow_self.le)
  have b : 2^(H+k)+6*k*2^k≤2^k*2^(H+1) := by
    rw [pow_add,pow_succ,mul_comm (2^k),mul_assoc (2^H) 2, mul_comm 2 (2^k),← mul_assoc (2^H)]
    have := Nat.mul_le_mul_right (2^k) z;omega
  have a := IslandRestart.count k (6*k) _ _ P b
  have c : tally (Lost k (6*k) P) (2^(H+k)) ≤ (6*k+1)^2*2^k*tally P (2^(H+1)) := by
    apply a.trans
    rw [pow_two,mul_assoc (6*k+1) (6*k+1),Nat.add_mul (6*k) 1 (2^k),one_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos k;omega))
  unfold F loss
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity : 0<(2:ℝ)^(H+k)).le)
  push_cast
  rw [pow_add (2:ℝ),pow_succ (2:ℝ) H]
  exact le_of_eq (by field_simp)

def bad (k : ℕ) (x : ℕ) := ¬Normal k x
theorem tail {k H : ℕ} (v : 6*k≤H) (w : H≤10*k) :
    F H (bad k) ≤ 2*exp (-(k:ℝ)/32768) := by
  have t := GuardClockTail.count H 0
  simp only [zero_add] at t
  have c : tally (bad k) (2^H)≤tally (fun x => breach H x H) (2^H) := by
    unfold tally;apply HubVariance.mono
    intro x _
    by_cases a : breach H x H
    · simp [bit,a];split <;> omega
    have z := normal v w (x:=x) a
    simp [bit,bad,z]
  have g : (k:ℝ)≤H := by exact_mod_cast (by omega : k≤H)
  unfold F
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr c) (exp_le_exp.mpr (by linarith : (k:ℝ)/32768≤H/32768)) (by positivity)
    (by positivity)).trans (by rw [mul_comm 2];linarith)

theorem bound {h k : ℕ} (l : 80≤h) (e : k=h/8) :
    F (h+2) (fun x => ¬Track k x) ≤
      (1+loss k+loss k*loss k)*(2*exp (-(k:ℝ)/32768)) := by
  let A := bad k
  let B := Lost k (6*k) A
  let C := Lost k (6*k) B
  have c (n : ℕ) : tally (fun x => ¬Track k x) n ≤ tally A n+tally B n+tally C n := by
    unfold tally
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [OddCharge.bill,OddCharge.bill,OddCharge.bill,OddCharge.bill]
      have w : bit (¬Track k n)≤bit (A n)+bit (B n)+bit (C n) := by
        by_cases a : A n
        · simp [bit,a];split_ifs <;> omega
        by_cases b : B n
        · simp [bit,a,b];split_ifs <;> omega
        by_cases d : C n
        · simp [bit,a,b,d];split_ifs <;> omega
        have t := extend (k:=k) (x:=n) ⟨by exact not_not.mp a,b,d⟩
        simp [bit,t]
      dsimp only at *
      omega
  have r : F (h+2) (fun x => ¬Track k x) ≤ F (h+2) A+F (h+2) B+F (h+2) C := by
    unfold F
    rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (c _)) (by positivity)
  let j := h+2-k
  let m := j+1-k
  have z (P : ℕ → Prop) : F (h+2) (Lost k (6*k) P)≤loss k*F (j+1) P := by
    have w := move k j (by unfold j;omega) P
    rwa [show j+k=h+2 by unfold j;omega] at w
  have y : F (j+1) B≤loss k*F (m+1) A := by
    have w := move k m (by unfold m j;omega) A
    rwa [show m+k=j+1 by unfold m j;omega] at w
  have p : 0≤loss k := by unfold loss;positivity
  rw [add_mul,add_mul,one_mul,mul_assoc (loss k)]
  exact r.trans (add_le_add (add_le_add (tail (by omega) (by omega))
    ((z A).trans (mul_le_mul_of_nonneg_left (tail (by unfold j;omega) (by unfold j;omega)) p)))
    ((z B).trans (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left
      (tail (by unfold m j;omega) (by unfold m j;omega)) p)) p)))

def failure (h x : ℕ) := ¬Track (h/8) x ∨ ¬Track (h/8) (x+1)
theorem both (h : ℕ) : rate failure h ≤ 8*F (h+2) (fun x => ¬Track (h/8) x) := by
  have u : tally (failure h) (2*2^h) ≤ 2*tally (fun x => ¬Track (h/8) x) (2^(h+2)) := by
    apply sumCover _ _ (fun y x => x≤y ∧ y≤x+1)
    · intro x l p
      rw [pow_add]
      rcases p with g|g
      · exact ⟨x,by omega,g,by omega⟩
      exact ⟨x+1,by omega,g,by omega⟩
    intro y _ _
    apply FloorUnion.cover _ (fun j x => x+j=y)
    · exact fun x _ p => ⟨y-x,by omega,by omega⟩
    intro i _ x _ z _ a b;omega
  unfold rate F
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by positivity : 0<(2:ℝ)^h).le)
  push_cast
  rw [pow_add (2:ℝ)]
  exact le_of_eq (by ring_nf)

theorem paid : Summable (rate failure) := by
  have z := (Real.summable_pow_mul_exp_neg_nat_mul 4
    (by norm_num : (0:ℝ)<1/524288)).mul_left 200000
  apply (summable_nat_add_iff 80).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    ((summable_nat_add_iff 80).mpr z)
  intro i
  let h := i+80
  let k := h/8
  apply (both h).trans
  apply le_trans (mul_le_mul_of_nonneg_left (bound (h:=h) (k:=k) (by unfold h;omega) rfl)
    (by norm_num : (0:ℝ)≤8))
  have q : (1:ℝ)≤h := by exact_mod_cast (by unfold h;omega : 1≤h)
  have v : (h:ℝ)≤16*k := by exact_mod_cast (by unfold k h;omega : h≤16*k)
  have a : (k:ℝ)≤h := by exact_mod_cast (by unfold k;omega : k≤h)
  have e : exp (-(k:ℝ)/32768)≤exp (-(1/524288:ℝ)*h) := exp_le_exp.mpr (by linarith)
  have u : 1+loss k+loss k*loss k≤12500*(h:ℝ)^4 := by
    have b : loss k≤98*(h:ℝ)^2 := by
      unfold loss
      have := pow_le_pow_left₀ (by positivity : 0≤6*(k:ℝ)+1) (by linarith : 6*(k:ℝ)+1≤7*h) 2
      nlinarith
    have c := mul_le_mul b b (by unfold loss;positivity) (by positivity)
    have d : 1≤(h:ℝ)^2 := one_le_pow₀ q
    nlinarith [pow_le_pow_right₀ q (by decide : 2≤4)]
  change _ ≤ 200000*((h:ℝ)^4*exp (-(1/524288:ℝ)*h))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul u (mul_le_mul_of_nonneg_left e
    (by norm_num : (0:ℝ)≤2)) (by positivity) (by positivity)) (by norm_num : (0:ℝ)≤8)).trans
    (le_of_eq (by ring))
#print axioms paid
end
end IslandRestartMass
