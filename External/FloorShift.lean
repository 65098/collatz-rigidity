import FloorBits
import FuseShift

/-! Signed testing of a residue histogram. Translation moves the test
through all columns. The two boundary strips cost at most twice the shift. -/
namespace FloorShift
open Finset FloorBits FloorForce FuseTime FuseWarm FuseShift GateTest Q3ShellCount Classical
noncomputable section
variable {s h T H R c : ℕ} {f : ℕ → ℝ}

theorem drift (N c : ℕ) (F : ℕ → ℝ) (b : ∀ j, |F j|≤1) :
    (∑ j ∈ range N, F j) ≤ (∑ j ∈ range N, F (j+c)) + 2*c := by
  have t : (∑ j ∈ range (N+c), F j) = ∑ j ∈ range (c+N), F j := by rw [Nat.add_comm N]
  rw [sum_range_add,sum_range_add] at t
  simp only [Nat.add_comm c] at t
  have u := sum_le_sum (s:=range c) (fun j _ => (abs_le.mp (b j)).2)
  have v := sum_le_sum (s:=range c) (fun j _ => (abs_le.mp (b (N+j))).1)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,mul_neg] at u v
  linarith only [t,u,v]

theorem shift (h c : ℕ) (w : ∀ j, |f j| ≤ 1) :
    (∑ b ∈ bad h, f b) ≤ (∑ b ∈ bad h, f (b+c)) +
      ((events 0 c (2^h) (2^h)).card:ℝ) + 2*c := by
  let F (j : ℕ) := if ¬Converges (2^h+j) then f (2^h+j) else 0
  have g (j : ℕ) : |F j| ≤ 1 := by unfold F; split; exact w _; norm_num
  have d (j : ℕ) : F (j+c) ≤
      (if ¬Converges (2^h+j) then f (2^h+j+c) else 0) +
      (if event 0 c (2^h+j) then (1:ℝ) else 0) := by
    simp only [F,←Nat.add_assoc,event,pow_zero,one_mul]
    have a := abs_le.mp (w (2^h+j+c))
    by_cases p : Converges (2^h+j) <;> by_cases q : Converges (2^h+j+c) <;>
      simp [p,q] <;> linarith only [a.1,a.2]
  have t := sum_le_sum (s:=range (2^h)) (fun j _ => d j)
  rw [sum_add_distrib] at t
  simp only [bad,sum_filter,box,sum_Ico_eq_sum_range,
    show 2^(h+1)-2^h=2^h by rw [pow_succ]; omega]
  have eq : ((events 0 c (2^h) (2^h)).card:ℝ) =
      ∑ j ∈ range (2^h), if event 0 c (2^h+j) then (1:ℝ) else 0 := by simp [events]
  rw [eq]
  exact (drift (2^h) c F g).trans (add_le_add t le_rfl)

theorem cycle (b s : ℕ) (f : ℕ → ℝ) :
    (∑ c ∈ range (2^s), f ((b+c)%2^s)) = ∑ j ∈ range (2^s), f j := by
  induction b with
  | zero => exact sum_congr rfl (by intro c hc; rw [zero_add,Nat.mod_eq_of_lt (mem_range.mp hc)])
  | succ b ih =>
    have q := sum_range_succ (fun i => f ((b+i)%2^s)) (2^s)
    rw [sum_range_succ' (fun i => f ((b+i)%2^s)) (2^s)] at q
    simp only [Nat.add_zero,Nat.add_mod_right,←Nat.add_assoc] at q
    rw [←ih]
    simp_rw [Nat.add_right_comm b 1]
    exact add_right_cancel q

theorem test {A : Finset ℕ} {M : ℝ}
    (q : ∀ c < 2^s, ∀ g : ℕ → ℝ, (∀ j, |g j|≤1) →
      (∑ b ∈ A, g b) ≤ (∑ b ∈ A, g (b+c)) + M)
    (w : ∀ j, |f j|≤1) :
    (2:ℝ)^s*(∑ j ∈ range (2^s), ((col A s j).card:ℝ)*f j) ≤
      (A.card:ℝ)*(∑ j ∈ range (2^s), f j) + 2^s*M := by
  have d := sum_le_sum (s:=range (2^s)) (fun c hc =>
    q c (mem_range.mp hc) (fun b => f (b%2^s)) (fun _ => w _))
  rw [sum_const,sum_add_distrib,sum_comm,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at d
  simp only [cycle,sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at d
  have e : (∑ b ∈ A, f (b%2^s)) = ∑ j ∈ range (2^s), ((col A s j).card:ℝ)*f j := by
    rw [←sum_fiberwise_of_maps_to (g:=fun b => b%2^s) (t:=range (2^s))
      (fun b _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos s)))]
    apply sum_congr rfl
    intro j _
    unfold col
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ hb => congrArg f (mem_filter.mp hb).2)
  rwa [e] at d

def deviation (A : Finset ℕ) (h s : ℕ) : ℝ :=
  (∑ j ∈ range (2^s), |avg A h s j - (A.card:ℝ)/2^h|)/2^s

theorem estimate {A : Finset ℕ} {M : ℝ} (l : s≤h)
    (q : ∀ c < 2^s, ∀ g : ℕ → ℝ, (∀ j, |g j|≤1) →
      (∑ b ∈ A, g b) ≤ (∑ b ∈ A, g (b+c)) + M) :
    deviation A h s ≤ M/2^h := by
  let f (j : ℕ) := if (0:ℝ) ≤ avg A h s j - (A.card:ℝ)/2^h then (1:ℝ) else -1
  have u := test (f:=f) q (fun j => by unfold f; split <;> norm_num)
  have v (j : ℕ) :
      |avg A h s j - (A.card:ℝ)/2^h| * 2^h =
        2^s * (((col A s j).card:ℝ)*f j) - (A.card:ℝ)*f j := by
    have z : |avg A h s j - (A.card:ℝ)/2^h| = (avg A h s j - (A.card:ℝ)/2^h)*f j := by
      unfold f
      split
      · rename_i h;rw [abs_of_nonneg h,mul_one]
      rename_i h;rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
    rw [z,avg,mul_right_comm,sub_mul,div_mul_cancel₀ _ (by positivity)]
    have t : (2:ℝ)^h=2^(h-s)*2^s := by rw [←pow_add,Nat.sub_add_cancel l]
    rw [t,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [deviation,div_le_div_iff₀ (by positivity) (by positivity),sum_mul]
  simp_rw [v]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,mul_comm M]
  linarith only [u]

theorem sharp (u : Ready T) (p : 0 < H) (l : s≤R*R) (a : clock H R≤h) :
    deviation (bad h) h s ≤ 2*price T R/H + 2*2^s/2^h := by
  have b : s≤h := by unfold clock at a; omega
  have d : 0<(H:ℝ) := by positivity
  rw [←mul_div_cancel_right₀ (2*price T R/H) (by positivity : (2:ℝ)^h ≠ 0),←add_div]
  apply estimate b
  intro c hc g w
  have y := uniform (x:=2^h) u p (Nat.zero_le R)
    (hc.le.trans (Nat.pow_le_pow_right (by decide : 0<2) l))
    (Nat.pow_le_pow_right (by decide : 0<2) a)
  push_cast at y
  apply (shift h c w).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  apply add_le_add
  · rw [div_mul_eq_mul_div,le_div_iff₀ d]
    linarith only [y]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.le) (by norm_num)

theorem bound (u : Ready T) (p : 0 < H) (l : s≤R*R) (a : clock H R≤h) :
    (∑ j ∈ range (2^s), |avg (bad h) h s j - ((bad h).card:ℝ)/2^h|)/2^s ≤
      4*price T R/H + 2*2^s/2^h := by
  apply (sharp u p l a).trans
  have g := positive T R
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl

#print axioms estimate
#print axioms sharp
#print axioms bound
end
end FloorShift
