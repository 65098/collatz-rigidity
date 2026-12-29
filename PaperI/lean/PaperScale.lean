import PaperBridge

/-! Explicit dyadic parameters for the fourteen-band energy bound. -/
namespace PaperScale

private theorem gap {a b c : ℕ} (h : 65*a + 41*b < 41*c) :
    (3:ℝ)^a*2^b < 2^c := by
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 41≠0)).mp
  rw [mul_pow, ←pow_mul, Nat.mul_comm a, pow_mul, ←pow_mul (2:ℝ) b, ←pow_mul (2:ℝ) c]
  have e : (3:ℝ)^41 ≤ 2^65 := by norm_num
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e a)
    (by positivity)) ?_
  rw [←pow_mul, ←pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  omega

variable {j d w y X : ℕ}

theorem estimates (hj : 4096 ≤ j) (dl : d = (j-1)/4+2) (wl : w = j/54)
    (hy : 2^(j-1) ≤ y) (hx : X^4 ≤ 2^(5*j)) :
    6*(3:ℝ)^(3*w)*(3/2:ℝ)^d<y ∧
    4*((3/2:ℝ)^d)^2*(2*X*3^w/(y:ℝ))<y ∧
    ((3/2:ℝ)^d)^3*(2*X*3^w/(y:ℝ))^2<y := by
  have yb : (2:ℝ)^(j-1) ≤ y := by exact_mod_cast hy
  have xb : (X:ℝ)^4 ≤ 2^(5*j) := by exact_mod_cast hx
  have yp : (0:ℝ)<y := lt_of_lt_of_le (by positivity) yb
  have big : 16*(3:ℝ)^(3*w)*(3/2:ℝ)^d<y := by
    have e := gap (a:=3*w+d) (b:=4) (c:=(j-1)+d) (by omega)
    rw [pow_add, pow_add] at e
    rw [div_pow, ←mul_div_assoc, div_lt_iff₀ (by positivity)]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right yb (by positivity))
    linarith only [e]
  have tiny : 16*(3/2:ℝ)^d<y := by
    apply lt_of_le_of_lt _ big
    gcongr
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  have p : 6*(3:ℝ)^(3*w)*(3/2:ℝ)^d<y := by
    apply lt_of_le_of_lt _ big
    gcongr
    norm_num
  have q : ((3/2:ℝ)^d)^3*(2*X*3^w/(y:ℝ))^2<y := by
    have e := gap (a:=6*d+4*w) (b:=4+5*j) (c:=6*(j-1)+6*d) (by omega)
    rw [pow_add, pow_add, pow_add] at e
    have v : ((3:ℝ)^d)^6*((3:ℝ)^w)^4*(2^4*(X:ℝ)^4)<(y:ℝ)^6*((2:ℝ)^d)^6 := by
      rw [←pow_mul, ←pow_mul, ←pow_mul, Nat.mul_comm d 6, Nat.mul_comm w 4]
      apply lt_of_le_of_lt _ (e.trans_le _)
      · gcongr
      · rw [Nat.mul_comm 6 (j-1),pow_mul]
        gcongr
    apply (pow_lt_pow_iff_left₀ (by positivity) yp.le (by decide : 2≠0)).mp
    rw [div_pow (3:ℝ)]
    field_simp
    linarith only [v]
  refine ⟨p,?_,q⟩
  apply (pow_lt_pow_iff_left₀ (by positivity) yp.le (by decide : 2≠0)).mp
  calc
    _ = (16*(3/2:ℝ)^d)*(((3/2:ℝ)^d)^3*(2*X*3^w/(y:ℝ))^2) := by ring
    _ < (y:ℝ)*y := mul_lt_mul_of_nonneg_of_pos tiny q.le (by positivity) yp
    _ = _ := by ring

theorem energy {S : Finset ℕ} (hj : 4096 ≤ j) (hy : 2^(j-1) ≤ y) (hx : X^4 ≤ 2^(5*j))
    (src : ∀ x ∈ S, TreeSidonHeight.source y ((j-1)/4+2) X x) :
    PaperEnergy.energy3 S ≤ 6*14^3*S.card^3 := by
  obtain ⟨p,s,q⟩ := estimates hj rfl rfl hy hx
  exact PaperEnergy.fourteen (j:=j) (w:=j/54) (by omega) rfl rfl src p s q

#print axioms estimates
#print axioms energy
end PaperScale
