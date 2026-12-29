-- Lean 4.30.0-rc2, joint cache TurnSeries, local StripMesh.
import StripMesh
namespace StripGrid
open LogApprox StripMesh Real
noncomputable section

theorem gap {a b N : ℕ} (p : 0<a) (l : a<b) (u : b≤N) :
    1/((N:ℝ)+1) < log b - log a := by
  have A : (0:ℝ)<a := by exact_mod_cast p
  have B : (0:ℝ)<b := by exact_mod_cast (p.trans l)
  have C : (b:ℝ)<(N:ℝ)+1 := by exact_mod_cast Nat.lt_succ_of_le u
  have D : (a:ℝ)+1≤b := by exact_mod_cast l
  have e := one_sub_inv_le_log_of_pos (div_pos B A)
  rw [log_div B.ne' A.ne',inv_div] at e
  apply (one_div_lt_one_div_of_lt B C).trans_le
  apply le_trans _ e
  field_simp
  linarith

theorem separated {p q L : ℕ} (pos : 0<q) (r : p≤3*q) (l : q≤L) :
    1/((2:ℝ)^(3*L)+1) < |q*log 3-p*log 2| := by
  have g : 3^q ≤ 2^(3*L) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3≤2^3) q).trans
      (Nat.pow_le_pow_right (by decide) l)
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show p≤3*L by omega)
  have n : 3^q ≠ 2^p := by
    intro e
    have t : 3∣2^p := e ▸ dvd_pow_self 3 pos.ne'
    exact (by decide : ¬ 3∣2) (Nat.prime_three.dvd_of_dvd_pow t)
  rcases lt_or_gt_of_ne n with x|x
  · have j := gap (by positivity) x h
    push_cast at j
    rw [log_pow,log_pow] at j
    exact j.trans_le (by rw [abs_sub_comm];exact le_abs_self _)
  · have j := gap (by positivity) x g
    push_cast at j
    rw [log_pow,log_pow] at j
    exact j.trans_le (le_abs_self _)

theorem interval (L : ℕ) : ∃ p q : ℕ, L<q ∧ q≤2^(3*L) ∧ Nat.Coprime p q ∧
    |α - (p:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
  let N := 2^(3*L)
  obtain ⟨r,w,u⟩ := exists_rat_abs_sub_le_and_den_le α (Nat.two_pow_pos (3*L))
  have hd : 1≤(r.den:ℝ) := by exact_mod_cast r.pos
  have hr : (0:ℝ)<r.den := by linarith
  have hn : (0:ℝ)<(N:ℝ)+1 := by positivity
  change |α - (r:ℝ)| ≤ 1 / (((N:ℝ)+1)*r.den) at w
  have v : |α - (r:ℝ)| ≤ 1 := by
    refine w.trans (div_le_self (by norm_num) ?_)
    exact one_le_mul_of_one_le_of_one_le (by simp) hd
  have r0 : 0≤(r:ℝ) := by linarith [(abs_le.mp v).2,one_lt]
  have hh := Rat.num_nonneg.mpr (show 0 ≤ r by exact_mod_cast r0)
  have e : (r:ℝ)=(r.num.natAbs:ℝ)/r.den := by
    rw [Rat.cast_def, ← Int.cast_natCast (R:=ℝ) r.num.natAbs,Int.natCast_natAbs,abs_of_nonneg hh]
  rw [e] at w v
  have t : 0<log 2 := log_pos (by norm_num)
  have a : α<2 := by
    rw [α,div_lt_iff₀ t]
    have s := log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
    rw [log_pow] at s;norm_num at s;linarith
  have m : r.num.natAbs ≤ 3*r.den := by
    have d : (r.num.natAbs:ℝ)/r.den ≤ 3 := by linarith [(abs_le.mp v).1]
    exact_mod_cast (div_le_iff₀ hr).mp d
  refine ⟨r.num.natAbs,r.den,?_,u,r.reduced,w.trans ?_⟩
  · by_contra! l
    have z := separated r.pos m l
    have j := (le_div_iff₀ (mul_pos hn hr)).mp w
    have f : |(r.den:ℝ)*log 3-r.num.natAbs*log 2| =
        |α - (r.num.natAbs:ℝ)/r.den| * r.den*log 2 := by
      have g : (r.den:ℝ)*log 3-r.num.natAbs*log 2 =
          (α - (r.num.natAbs:ℝ)/r.den)*r.den*log 2 := by
        unfold α;field_simp
      rw [g,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos t]
    apply z.not_ge
    rw [f]
    have zN : (2:ℝ)^(3*L) = N := by unfold N;push_cast;rfl
    rw [zN]
    apply (le_div_iff₀ hn).mpr
    have d := mul_le_mul_of_nonneg_right j t.le
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.le_succ_of_le u : r.den≤N+1)) hr.le
-- The modular grid and phase transfer are adapted from LogApprox.grid/dense.
-- We carry the upper bound throughout.
theorem gridRange (L : ℕ) :
    ∃ q : ℕ, L < q ∧ q≤2^(3*L) ∧ ∀ j : ℕ, j < q →
      ∃ i : ℕ, i < q ∧ ∃ z : ℤ, |i*α - (j : ℝ)/q - z| ≤ 1/(q : ℝ) := by
  obtain ⟨p,q,hq,hu,hc,ha⟩ := interval L
  refine ⟨q,hq,hu,?_⟩
  intro j hj
  obtain ⟨i,hi,hm⟩ := Nat.exists_mul_mod_eq_of_coprime j hc (by omega)
  rw [Nat.mod_eq_of_lt hj] at hm
  refine ⟨i,hi,↑(p*i/q),?_⟩
  have e := Nat.mod_add_div (p*i) q
  rw [hm] at e
  have er : (j : ℝ) + q * ((p*i/q : ℕ) : ℝ) = p * (i : ℝ) := by exact_mod_cast e
  have h : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [Int.cast_natCast, show i*α - (j : ℝ)/q - ((p*i/q : ℕ) : ℝ) = i*(α-(p : ℝ)/q) by
    field_simp
    linarith, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  exact (mul_le_mul (show (i : ℝ) ≤ q by exact_mod_cast hi.le) ha (abs_nonneg _) h.le).trans
    (by field_simp; exact le_rfl)

/-- One denominator works simultaneously for every starting phase and target. -/
theorem mesh (L : ℕ) :
    ∃ q : ℕ, L < q ∧ q≤2^(3*L) ∧ ∀ u v : ℝ, ∃ i : ℕ, i < q ∧
      ∃ z : ℤ, |(u+i*α) - v - z| ≤ 2/(q : ℝ) := by
  obtain ⟨q,hq,hu,hg⟩ := gridRange L
  refine ⟨q,hq,hu,?_⟩
  intro u v
  have h : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let w := Int.fract (v-u)
  let j := ⌊w*q⌋₊
  have hn : 0 ≤ w*q := mul_nonneg (Int.fract_nonneg _) h.le
  have hj : j < q := (Nat.floor_lt hn).mpr (mul_lt_of_lt_one_left h (Int.fract_lt_one _))
  obtain ⟨i,hi,z,hz⟩ := hg j hj
  refine ⟨i,hi,z-⌊v-u⌋,?_⟩
  have low : (j : ℝ)/q ≤ w := (div_le_iff₀ h).mpr (Nat.floor_le hn)
  have high : w < (j : ℝ)/q + 1/q := by
    rw [← add_div]
    exact (lt_div_iff₀ h).mpr (Nat.lt_floor_add_one _)
  change (j : ℝ)/q ≤ v-u-↑⌊v-u⌋ at low
  change v-u-↑⌊v-u⌋ < (j : ℝ)/q + 1/q at high
  rw [Int.cast_sub, abs_le, show (2 : ℝ)/q = 1/q + 1/q by ring]
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  constructor <;> linarith [one_div_pos.mpr h]


theorem bounded (H : ℕ) : ∃ k, H≤k ∧ k≤2^(H+7) ∧ Good k := by
  obtain ⟨q,hq,r,a⟩ := mesh (2^(H+5))
  have hp := Nat.two_pow_pos (H+5)
  let k := q.log2-5
  have h : H+5 ≤ q.log2 := (Nat.le_log2 (by omega)).mpr hq.le
  have e : q.log2 = k+5 := by unfold k; omega
  have u := Nat.log2_self_le (show q≠0 by omega)
  have v : q < 2^(q.log2+1) := Nat.lt_log2_self
  have z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (u.trans r)
  have t : 2^(H+7) = 2^(H+5)*4 := by rw [show H+7=H+5+2 by omega,pow_add];rfl
  rw [e,pow_add] at u
  rw [e,show k+5+1=k+6 by omega,pow_add] at v
  have := Nat.two_pow_pos k
  exact ⟨k,by omega,by omega,q,by omega,by omega,a⟩

#print axioms interval
#print axioms bounded
end
end StripGrid
