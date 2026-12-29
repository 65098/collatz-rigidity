-- Lean 4.30.0-rc2. A uniform, summable bound at twice the free bit length.
import StripTarget
namespace StripProportion
open StripTarget StripPrice CrossScale Clock24 Real Classical
noncomputable section

def rate (W : ℕ) := 544*((W:ℝ)^4*exp (-(W:ℝ)*(1/32768)))

theorem paid : Summable rate := by
  unfold rate
  simpa only [neg_mul,mul_neg,mul_comm] using
    (Real.summable_pow_mul_exp_neg_nat_mul 4 (by norm_num : (0:ℝ)<1/32768)).mul_left 544

theorem arithmetic {W M a : ℕ} (p : M≤2^(W/48)) :
    M*price W a W*2^(W/48) ≤ 32*(W+1)^2*2^W := by
  have f : factor W a ≤ (W+1)*2^depth W := by
    unfold factor
    rw [Nat.succ_mul]
    have := Nat.div_le_self (W*2^depth W) (3^a)
    have := Nat.two_pow_pos (depth W)
    omega
  unfold StripTarget.price cap
  have v : 2^(W/48+depth W+(17*W+23)/24+W/48) ≤ 2^(W+2) := by
    exact Nat.pow_le_pow_right (by decide) (by unfold depth;omega)
  calc
    _ ≤ 2^(W/48)*((W+1)*((W+1)*2^depth W)*8*2^((17*W+23)/24))*2^(W/48) := by gcongr
    _ = 8*(W+1)^2*2^(W/48+depth W+(17*W+23)/24+W/48) := by
      rw [pow_add,pow_add 2 (W/48+depth W),pow_add 2 (W/48) (depth W)];ring
    _ ≤ 8*(W+1)^2*2^(W+2) := Nat.mul_le_mul_left _ v
    _ = _ := by rw [pow_add 2 W];ring

theorem exponent {W : ℕ} (l : 96≤W) : exp ((W:ℝ)/32768) ≤ 2^(W/48) := by
  have e : exp (1/2)≤2 := by
    have v := Real.add_one_le_exp (-(1/2:ℝ))
    rw [exp_neg] at v
    have t : 1/2 ≤ 1/exp (1/2) := by rw [one_div (exp _)];linarith
    linarith [(le_div_iff₀ (exp_pos _)).mp t]
  have g : (W:ℝ) ≤ 16384*((W/48:ℕ):ℝ) := by exact_mod_cast (by omega : W≤16384*(W/48))
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le e (W/48))
  rw [← exp_nat_mul,exp_le_exp];linarith

theorem uniform {W B r : ℕ} {Y : Finset ℕ} (l : 96≤W) (v : Y.card≤2^(W/48)) :
    ((hits r B W W Y).card:ℝ)*exp (W/32768:ℝ) ≤ 34*((W:ℝ)+1)^2*2^W := by
  have c : ((hits r B W W Y).card:ℝ) ≤ ((miss W B r).card:ℝ)+
      (Y.card:ℝ)*(price W (odds r B) W:ℝ) := by exact_mod_cast StripTarget.count r B W W Y
  have a : (Y.card:ℝ)*(price W (odds r B) W:ℝ)*2^(W/48) ≤ 32*((W:ℝ)+1)^2*2^W := by
    exact_mod_cast arithmetic (a:=odds r B) v
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  rw [add_mul]
  have e := (mul_le_mul_of_nonneg_left (exponent l)
    (by positivity : 0≤(Y.card:ℝ)*(price W (odds r B) W:ℝ))).trans a
  have s := StripPrice.scarce W B r
  have o := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ ((W:ℝ)+1)^2 by
    nlinarith [Nat.cast_nonneg (α:=ℝ) W]) (show (0:ℝ)≤2^W by positivity)
  linarith only [o,s,e]

theorem selected {W B r : ℕ} {Y S : Finset ℕ} (l : 96≤W) (v : Y.card≤2^(W/48))
    (s : S⊆Finset.range (2^W)) (m : 2^W<S.card*(W+1)^2) :
    ((S.filter (fun t => run (r+2^B*t) (B+W+W)∈Y)).card:ℝ) ≤ rate W * S.card := by
  have c : (2:ℝ)^W ≤ (S.card:ℝ)*((W:ℝ)+1)^2 := by exact_mod_cast m.le
  have a := mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ)≤34*((W:ℝ)+1)^2)
  have b : ((W:ℝ)+1)^4≤16*(W:ℝ)^4 := by
    have h : (W:ℝ)+1≤2*(W:ℝ) := by
      have z : (96:ℝ)≤W := by exact_mod_cast l
      linarith
    simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ (by positivity) h 4
  have h : (S.filter (fun t => run (r+2^B*t) (B+W+W)∈Y)) ⊆ hits r B W W Y :=
    fun _ y => Finset.mem_filter.mpr ⟨s (Finset.mem_filter.mp y).1,(Finset.mem_filter.mp y).2⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card h)).trans
  unfold rate
  rw [show -(W:ℝ)*(1/32768)= -((W:ℝ)/32768) by ring,exp_neg,
    ← div_eq_mul_inv,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  exact ((uniform (B:=B) (r:=r) l v).trans a).trans (by
    linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) S.card)])
#print axioms paid
#print axioms uniform
#print axioms selected
end
end StripProportion
