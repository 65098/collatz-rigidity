import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

namespace LogApprox

noncomputable def α : ℝ := Real.log 3 / Real.log 2

theorem one_lt : 1 < α :=
  (one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    (Real.log_lt_log (by norm_num) (by norm_num))

private theorem cast_nonneg_rat {r : ℚ} (h : 0 ≤ (r : ℝ)) :
    (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by
  have hn := Rat.num_nonneg.mpr (show 0 ≤ r by exact_mod_cast h)
  rw [Rat.cast_def, ← Int.cast_natCast (R := ℝ) r.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hn]

theorem irrational : Irrational α := by
  rintro ⟨r, hr⟩
  have e := (cast_nonneg_rat (r := r) (hr.symm ▸ (zero_le_one.trans one_lt.le) : 0 ≤ (r : ℝ))).symm.trans hr
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  unfold α at e
  have h := (div_eq_div_iff hd.ne' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp e
  have eq : (3 : ℝ)^r.den = 2^r.num.natAbs := by
    apply Real.log_injOn_pos (show (0 : ℝ) < 3^r.den by positivity)
      (show (0 : ℝ) < 2^r.num.natAbs by positivity)
    rw [Real.log_pow, Real.log_pow, h, mul_comm]
  have eqn : 3^r.den = 2^r.num.natAbs := by exact_mod_cast eq
  have dvd : 3 ∣ 2^r.num.natAbs := eqn ▸ dvd_pow_self 3 r.pos.ne'
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)

theorem approx (L : ℕ) :
    ∃ p q : ℕ, L < q ∧ Nat.Coprime p q ∧ |α - (p : ℝ)/q| ≤ 1/(q : ℝ)^2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (α + 1)
  have inf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational
  by_contra h
  apply inf
  apply (((Set.finite_Iic (M*L)).prod (Set.finite_Iic L)).image
    (fun x : ℕ × ℕ => (x.1 : ℚ) / x.2)).subset
  intro r hr
  change |α - (r : ℝ)| < 1/(r.den : ℝ)^2 at hr
  have hd : 1 ≤ (r.den : ℝ) := by exact_mod_cast (show 1 ≤ r.den from r.pos)
  have hb1 : 1/(r.den : ℝ)^2 ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (r.den : ℝ)^2 from one_le_pow₀ hd)
  have he := abs_lt.mp (hr.trans_le hb1)
  have hn : 0 ≤ (r : ℝ) := by linarith [one_lt]
  have hc := cast_nonneg_rat hn
  have hl : r.den ≤ L := le_of_not_gt fun g =>
    h ⟨_, _, g, r.reduced, (hc ▸ hr.le : |α - (r.num.natAbs : ℝ)/r.den| ≤ 1/(r.den : ℝ)^2)⟩
  have hb : (r.num.natAbs : ℝ) / r.den < M := by rw [← hc]; linarith
  have hp : r.num.natAbs ≤ M*r.den := by
    exact_mod_cast ((div_lt_iff₀ (by linarith : (0 : ℝ) < r.den)).mp hb).le
  refine ⟨(r.num.natAbs, r.den), ⟨hp.trans (Nat.mul_le_mul_left M hl), hl⟩, ?_⟩
  have hnum := Rat.num_nonneg.mpr (show 0 ≤ r by exact_mod_cast hn)
  change (r.num.natAbs : ℚ) / r.den = r
  rw [← Int.cast_natCast (R := ℚ) r.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hnum, Rat.num_div_den]

theorem grid (L : ℕ) :
    ∃ q : ℕ, L < q ∧ ∀ j : ℕ, j < q →
      ∃ i : ℕ, i < q ∧ ∃ z : ℤ, |i*α - (j : ℝ)/q - z| ≤ 1/(q : ℝ) := by
  obtain ⟨p,q,hq,hc,ha⟩ := approx L
  refine ⟨q,hq,?_⟩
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
theorem dense (L : ℕ) :
    ∃ q : ℕ, L < q ∧ ∀ u v : ℝ, ∃ i : ℕ, i < q ∧
      ∃ z : ℤ, |(u+i*α) - v - z| ≤ 2/(q : ℝ) := by
  obtain ⟨q,hq,hg⟩ := grid L
  refine ⟨q,hq,?_⟩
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

end LogApprox
