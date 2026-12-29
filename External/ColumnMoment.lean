import ColumnExcess
namespace ColumnMoment
open Finset Classical Clock24 CrossScale NearColumns ColumnKernel ColumnExcess
noncomputable section
variable {t k h v D : ℕ}

theorem tight (k t v : ℕ) (lo : ℕ := k) :
    ((Icc lo (2*k)).filter fun h => active h t v).card ≤ 3 := by
  let S := (Icc lo (2*k)).filter fun h => active h t v
  rcases S.eq_empty_or_nonempty with e|a
  · change S.card ≤ _
    simp [e]
  let j := S.min' a
  have r := (mem_filter.mp (show j ∈ S from min'_mem S a)).2.2
  have sub : S ⊆ Ico j (j+3) := by
    intro b B
    refine mem_Ico.mpr ⟨min'_le S _ B,?_⟩
    have l := (mem_filter.mp B).2.1
    by_contra! w
    have p := Nat.mul_le_mul_right (step t v) (Nat.pow_le_pow_right (by decide : 0 < 2) w)
    rw [pow_add] at p
    linarith only [p,l,r]
  exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)

theorem count (T : t ∈ range (20*k+1)) (v h : ℕ) :
    step t v * (∑ z ∈ range (modulus k), inc h t v z) ≤ modulus k := by
  let S := (range (modulus k)).filter fun z =>
    active h t v ∧ z % step t v = run v t % step t v
  have p : 0 < step t v := by unfold step;positivity
  have u := mem_range.mp T
  have e : step t v ∣ modulus k := pow_dvd_pow 3 ((Competition.oddsBound v t).trans (by omega))
  have l : S.card ≤ modulus k / step t v := by
    apply le_trans _ (card_range _).le
    apply card_le_card_of_injOn (fun i => i/step t v)
    · intro i a
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul p,Nat.div_mul_cancel e]
      exact mem_range.mp (mem_filter.mp a).1
    intro i a j q f
    change i/step t v = j/step t v at f
    have c := Nat.mod_add_div i (step t v)
    rw [(mem_filter.mp a).2.2,←(mem_filter.mp q).2.2,f,Nat.mod_add_div] at c
    exact c.symm
  have g := (Nat.mul_le_mul_left _ l).trans (Nat.mul_div_cancel' e).le
  simpa [inc,S] using g

def atLevel (k t v h : ℕ) : ℝ :=
  ((∑ z ∈ range (modulus k), inc h t v z:ℕ):ℝ) / ((modulus k:ℝ)*2^h)

theorem one (T : t ∈ range (20*k+1)) (v : ℕ) :
    ∑ h ∈ Icc k (2*k), atLevel k t v h ≤ 24/(2:ℝ)^t := by
  have a (h : ℕ) : atLevel k t v h ≤ if active h t v then 8/(2:ℝ)^t else 0 := by
    split
    · rename_i w
      have p : 0 < modulus k := by unfold modulus;positivity
      unfold atLevel
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have u := Nat.mul_le_mul_left (∑ z ∈ range (modulus k), inc h t v z) w.2.le
      have e : (∑ z ∈ range (modulus k), inc h t v z)*2^t ≤ 8*(modulus k*2^h) := by
        linarith only [u,Nat.mul_le_mul_left (8*2^h) (count T v h)]
      exact_mod_cast e
    · rename_i w
      simp [atLevel,inc,w]
  apply (sum_le_sum (fun i _ => a i)).trans
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have z : (((Icc k (2*k)).filter fun h => active h t v).card:ℝ) ≤ 3 := by
    exact_mod_cast tight k t v
  linarith

theorem bounded (k D : ℕ) : noise k D ≤ 960 := by
  have e (h : ℕ) : 2*(tail k h D:ℝ)/(modulus k*(2:ℝ)^h) ≤
      2*∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t), atLevel k t v h := by
    have y : tail k h D ≤ ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t),
        ∑ z ∈ range (modulus k), inc h t v z := by
      apply (sum_le_sum (s:=range (modulus k)) (fun z _ =>
        show excess k h D z ≤ weight k h z from Nat.sub_le ..)).trans
      unfold weight
      rw [sum_comm]
      exact sum_le_sum fun _ _ => sum_comm.le
    unfold atLevel
    simp_rw [←sum_div,←Nat.cast_sum]
    rw [mul_div_assoc]
    gcongr
  unfold noise
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum (fun h _ => e h)).trans
  rw [←mul_sum,sum_comm]
  have f (t) (T : t ∈ range (20*k+1)) :
      (∑ h ∈ Icc k (2*k), ∑ v ∈ range (2^t), atLevel k t v h) ≤ 24 := by
    rw [sum_comm]
    apply (sum_le_sum (fun v _ => one T v)).trans
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum f) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith
#print axioms bounded
end
end ColumnMoment
