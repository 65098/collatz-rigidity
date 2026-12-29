-- Lean 4.30.0-rc2. Adaptive stopping bound using GuardClockTail.pair.
import IslandLadderPort
namespace StripNoise
open IslandRestart IslandRestartMass IslandLadder IslandLadderLog GuardClockTail GuardRunStack
open Classical PrimitiveRoots WordCover Real Clock24 CrossScale
noncomputable section

def radius (h : ℕ) := 7*(((h+1)*(h.log2+1)).sqrt+1)
def deviant (h x n : ℕ) := ∃ i≤n, i+radius h<2*odds x i ∨ 2*odds x i+radius h < i
def bankAt (a : ℝ) (x i : ℕ) := val a x i + val (-a) x i
def stakeAt (a : ℝ) (h x i : ℕ) :=
  if deviant h x i then ((h:ℝ)+1)^6 else bankAt a x i

theorem params (h : ℕ) : ∃ a : ℝ, 0≤a ∧
    ((h:ℝ)+1)^6 ≤ exp (a*radius h-h*a^2/2) := by
  let w := ((h+1)*(h.log2+1)).sqrt+1
  have z := Nat.lt_succ_sqrt ((h+1)*(h.log2+1))
  have q : ((h:ℝ)+1)*(h.log2+1:ℝ)≤(w:ℝ)^2 := by
    rw [pow_two];exact_mod_cast z.le
  have p : (0:ℝ)<w := by unfold w;positivity
  let a : ℝ := (h.log2+1:ℝ)/w
  refine ⟨a,by unfold a;positivity,?_⟩
  have c : (h:ℝ)+1≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h))
  have b : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  apply le_trans (pow_le_pow_left₀ (by positivity) (c.trans
    (pow_le_pow_left₀ (by norm_num) b _)) 6)
  rw [← pow_mul,← Real.exp_nat_mul,exp_le_exp]
  have d : h*a^2≤(h.log2+1:ℝ) := by
    unfold a;rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have s := mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ)≤h.log2+1)
    linarith [sq_nonneg (h.log2+1:ℝ)]
  have e : a*radius h = 7*(h.log2+1:ℝ) := by
    change a*((7*w:ℕ):ℝ) = _
    push_cast;unfold a;field_simp
  push_cast;linarith [Nat.cast_nonneg (α:=ℝ) h.log2]

theorem jump {h x n : ℕ} {a : ℝ} (p : 0≤a)
    (c : ((h:ℝ)+1)^6 ≤ exp (a*radius h-h*a^2/2)) (m : n+1≤h)
    (b : deviant h x (n+1)) (u : ¬deviant h x n) :
    ((h:ℝ)+1)^6 ≤ bankAt a x (n+1) := by
  obtain ⟨i,l,g⟩ := b
  have w : i=n+1 := by by_contra t;exact u ⟨i,by omega,g⟩
  subst i
  have y := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr m) (sq_nonneg a)
  apply c.trans
  unfold bankAt val dev
  rcases g with v|v
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp]
    have e : ((n+1:ℕ):ℝ)+radius h ≤ 2*(odds x (n+1):ℝ) := by exact_mod_cast v.le
    linarith [mul_le_mul_of_nonneg_left e p]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [exp_le_exp]
  have e : 2*(odds x (n+1):ℝ)+radius h ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast v.le
  linarith [mul_le_mul_of_nonneg_left e p]

theorem fold (h n m : ℕ) {a : ℝ} (p : 0≤a)
    (c : ((h:ℝ)+1)^6 ≤ exp (a*radius h-h*a^2/2)) (v : n≤h) :
    (∑ i ∈ Finset.range (2^n), stakeAt a h (m+i) n)≤2*2^n := by
  induction n with
  | zero =>
    have b : ¬deviant h m 0 := by
      rintro ⟨i,l,e⟩
      rw [show i=0 by omega,odds] at e;omega
    simp [stakeAt,b,bankAt,val,dev,odds];norm_num
  | succ n ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply le_trans (b:=∑ i ∈ Finset.range (2^n),2*stakeAt a h (m+i) n)
    · apply Finset.sum_le_sum
      intro i _
      rw [add_comm (2^n),← add_assoc]
      let x := m+i
      have w : deviant h (x+2^n) n ↔ deviant h x n := by
        have e (j : ℕ) (u : j≤n) : odds (x+2^n) j=odds x j := by
          have f := (DeepFork.shadow x (2^(n-j)) j).1
          rw [← pow_add,Nat.add_sub_of_le u] at f
          exact f
        constructor <;> rintro ⟨j,l,r⟩ <;> exact ⟨j,l,by simpa only [e j l] using r⟩
      have f (y : ℕ) (b : deviant h y n) : deviant h y (n+1) := by
        obtain ⟨i,l,e⟩ := b
        exact ⟨i,by omega,e⟩
      change stakeAt a h x (n+1)+stakeAt a h (x+2^n) (n+1)≤2*stakeAt a h x n
      by_cases b : deviant h x n
      · simp only [stakeAt,if_pos b,if_pos (f _ b),if_pos (f _ (w.mpr b)),two_mul]
        exact le_rfl
      have u (y : ℕ) (z : ¬deviant h y n) : stakeAt a h y (n+1)≤bankAt a y (n+1) := by
        unfold stakeAt
        split
        · exact jump p c v (by assumption) z
        exact le_rfl
      rw [show stakeAt a h x n=bankAt a x n by simp [stakeAt,b]]
      apply le_trans (add_le_add (u x b) (u _ (mt w.mp b)))
      unfold bankAt
      linarith [pair a x n,pair (-a) x n]
    rw [← Finset.mul_sum,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)

def event (h d x : ℕ) := deviant h x (h-d)
theorem chunk (h d m : ℕ) :
    (tally (fun i => event h d (m+i)) (2^(h-d)):ℝ)*((h:ℝ)+1)^6 ≤ 2*2^(h-d) := by
  obtain ⟨a,p,c⟩ := params h
  rw [GuardArmWalk.asSum,Finset.sum_mul]
  apply le_trans _ (fold h (h-d) m p c (by omega))
  apply Finset.sum_le_sum
  intro i _
  by_cases b : deviant h (m+i) (h-d)
  · simp [stakeAt,b,bit,event]
  simp [stakeAt,b,bit,event]
  unfold bankAt val;positivity
-- The single pullback accounting follows IslandLadderMass with d-dependent events.
theorem repeatTail {h d H : ℕ} (l : h-d≤H) :
    F H (event h d) ≤ 2*(1/((h:ℝ)+1)^6) := by
  have q (n : ℕ) : (tally (event h d) (n*2^(h-d)):ℝ)*((h:ℝ)+1)^6 ≤
      2*(n:ℝ)*2^(h-d) := by
    induction n with
    | zero => simp [tally,OddCharge.bill]
    | succ n ih =>
      have t := chunk h d (n*2^(h-d))
      rw [GuardArmWalk.asSum] at t ih
      rw [Nat.succ_mul,GuardArmWalk.asSum,Finset.sum_range_add,add_mul,Nat.cast_succ]
      unfold event at *
      linarith
  have w := q (2^(H-(h-d)))
  rw [← pow_add,Nat.sub_add_cancel l,Nat.cast_pow,Nat.cast_ofNat,mul_assoc 2,
    ← pow_add,Nat.sub_add_cancel l] at w
  unfold F
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  exact w

theorem pull {d h k : ℕ} (l : d+6*k≤h) (v : 6*h≤2^(6*k)) :
    F (h+1) (Lost d (6*h) (event h d)) ≤ loss h*(2*(1/((h:ℝ)+1)^6)) := by
  let H := h+1-d
  have z : 6*h≤2^H := v.trans (Nat.pow_le_pow_right (by decide) (by unfold H;omega))
  have b : 2^(H+d)+6*h*2^d≤2^d*2^(H+1) := by
    rw [pow_add,pow_succ,mul_comm (2^d),mul_assoc (2^H) 2, mul_comm 2 (2^d),← mul_assoc (2^H)]
    have := Nat.mul_le_mul_right (2^d) z;omega
  have a := IslandRestart.count d (6*h) _ _ (event h d) b
  have c : tally (Lost d (6*h) (event h d)) (2^(H+d)) ≤ (6*h+1)^2*2^d*tally (event h d) (2^(H+1)) := by
    apply a.trans
    rw [pow_two,mul_assoc (6*h+1) (6*h+1),Nat.add_mul (6*h) 1 (2^d),one_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos d;omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left (repeatTail (H:=H+1) (d:=d) (h:=h)
    (by unfold H;omega)) (by unfold loss;positivity : 0≤loss h))
  rw [show h+1=H+d by unfold H;omega]
  unfold F loss
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity : 0<(2:ℝ)^(H+d)).le)
  push_cast
  rw [pow_add (2:ℝ),pow_succ (2:ℝ) H]
  exact le_of_eq (by field_simp)


def noiseK (k h x : ℕ) := ∃ d, d+6*k≤h ∧ Lost d (6*h) (event h d) x
theorem allDepth {k h : ℕ} (v : 6*h≤2^(6*k)) :
    F (h+1) (noiseK k h) ≤ (h+1:ℝ)*(loss h*(2*(1/((h:ℝ)+1)^6))) := by
  let P (d x : ℕ) := d+6*k≤h ∧ Lost d (6*h) (event h d) x
  let N := 2^(h+1)
  have r (d : ℕ) : F (h+1) (P d)≤loss h*(2*(1/((h:ℝ)+1)^6)) := by
    by_cases p : d+6*k≤h
    · simpa only [P,p,true_and] using pull p v
    unfold F
    rw [GuardArmWalk.asSum]
    simp [P,p,bit]
    unfold loss;positivity
  apply le_trans (b:=∑ d ∈ Finset.range (h+1), F (h+1) (P d))
  · unfold F
    simp_rw [GuardArmWalk.asSum]
    rw [← Finset.sum_div,Finset.sum_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    by_cases f : noiseK k h x
    · rw [bit,if_pos f]
      obtain ⟨d,u,w⟩ := f
      have a : P d x := ⟨u,w⟩
      apply le_trans _ (Finset.single_le_sum (f:=fun j => (bit (P j x):ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : d<h+1)))
      simp [bit,a]
    rw [bit,if_neg f,Nat.cast_zero]
    positivity
  simpa using Finset.sum_le_card_nsmul (Finset.range (h+1)) (fun d => F (h+1) (P d))
    _ (fun d _ => r d)

def noise (h x : ℕ) := noiseK (IslandLadderLog.step h) h x
theorem paid : Summable (rate noise) := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(3:ℕ))).mul_left 392
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    ((summable_nat_add_iff 1).mpr a)
  intro h
  have w : rate noise h=2*F (h+1) (noise h) := by
    unfold rate noise F
    rw [pow_succ' 2 h,pow_succ' (2:ℝ) h];field_simp
  rw [w]
  apply le_trans (mul_le_mul_of_nonneg_left (allDepth (cap h)) (by norm_num : (0:ℝ)≤2))
  have y : loss h≤98*((h:ℝ)+1)^2 := by
    unfold loss
    have := pow_le_pow_left₀ (by positivity : 0≤6*(h:ℝ)+1)
      (by linarith : 6*(h:ℝ)+1≤7*(h+1:ℝ)) 2
    nlinarith
  apply le_trans (b:=2*(((h:ℝ)+1)*(98*((h:ℝ)+1)^2*(2*(1/((h:ℝ)+1)^6)))))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul y
      (mul_le_mul_of_nonneg_left (le_refl (1/((h:ℝ)+1)^6)) (by norm_num : (0:ℝ)≤2))
      (by positivity) (by positivity)) (by positivity)) (by norm_num)
  push_cast
  exact le_of_eq (by field_simp;ring)


#print axioms paid
end
end StripNoise
