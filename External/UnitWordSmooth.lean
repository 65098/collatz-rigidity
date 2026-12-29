import UnitWordRange

/-! Finite periodic smoothing for arbitrary selections of valid inverse words. -/
namespace UnitWord
open Finset SyracuseBalance
noncomputable section

theorem width {B i s y : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, legal y w ∧ w.length=i ∧ w.sum=s ∧ slow B w) (a : A.Nonempty) :
    ∃ L W : ℕ, (∀ w ∈ A, L ≤ endpoint y w ∧ endpoint y w ≤ L+W) ∧
      factor i s * W ≤ 4 * (2:ℝ)^B := by
  obtain ⟨u,b,m⟩ := exists_min_image A (endpoint y) a
  obtain ⟨v,c,n⟩ := exists_max_image A (endpoint y) a
  have l := m v c
  refine ⟨endpoint y u, endpoint y v - endpoint y u, ?_, ?_⟩
  · intro w r
    rw [Nat.add_sub_of_le l]
    exact ⟨m w r,n w r⟩
  obtain ⟨hu,iu,su,ru⟩ := h u b
  obtain ⟨hv,iv,sv,rv⟩ := h v c
  have low := (gap hu ru).2
  have high := (gap hv rv).1
  rw [iu,su] at low
  rw [iv,sv] at high
  rw [Nat.cast_sub l]
  linarith only [low,high,show 0 ≤ (2:ℝ)^B * (6/7:ℝ)^i by positivity]

theorem blocks {B i s q W : ℕ} (p : 19*i ≤ 10*(s+B)) (r : 8*q ≤ i)
    (l : factor i s * W ≤ 4 * (2:ℝ)^B) :
    factor i s * (((W/3^q : ℕ) : ℝ)+1) ≤ 5 * (2:ℝ)^B / 3^q := by
  have m : (((W/3^q : ℕ) : ℝ)) * 3^q ≤ W := by
    exact_mod_cast Nat.div_mul_le_self W (3^q)
  have d := mul_le_mul_of_nonneg_left m (factor_pos i s).le
  rw [le_div_iff₀ (by positivity)]
  linarith only [precision p r,l,d]

/-- Fixed total exponent s. The bound is uniform in y, i, s and q. -/
theorem fixed {B i s y q : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, legal y w ∧ w.length=i ∧ w.sum=s ∧ slow B w)
    (r : 8*q ≤ i) (f : Z q → ℝ) (p : ∀ z, 0 ≤ f z) :
    (∑ w ∈ A, factor i s * f (endpoint y w)) ≤
      5 * (2:ℝ)^B * ((∑ z, f z) / 3^q) := by
  have u : 0 ≤ ∑ z, f z := sum_nonneg fun z _ => p z
  rcases A.eq_empty_or_nonempty with e|a
  · rw [e,sum_empty]
    positivity
  obtain ⟨L,W,t,b⟩ := width h a
  have l := periodic (y:=y) (s:=s) (fun w d => ⟨(h w d).1,(h w d).2.2.1⟩) t q f p
  obtain ⟨w,d⟩ := a
  obtain ⟨_,j,k,sw⟩ := h w d
  have v := final_slow sw
  rw [j,k] at v
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left l (factor_pos i s).le)
  rw [←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (blocks v r b) u)
  exact le_of_eq (by ring)

/-- All retained words together. Only the terminal upper bound on the
total exponent is needed, in addition to the lower bounds at every prefix. -/
theorem smooth {B i y q : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, legal y w ∧ w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w)
    (r : 8*q ≤ i) (f : Z q → ℝ) (p : ∀ z, 0 ≤ f z) :
    (∑ w ∈ A, factor i w.sum * f (endpoint y w)) ≤
      ((3*(i:ℝ)+B+1) * (5 * (2:ℝ)^B)) * ((∑ z, f z) / 3^q) := by
  have m : ∀ w ∈ A, w.sum ∈ range (3*i+B+1) := by
    intro w d
    have := (h w d).2.2.1
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=List.sum) m]
  apply le_trans (b := ∑ _s ∈ range (3*i+B+1), 5 * (2:ℝ)^B * ((∑ z, f z) / 3^q))
  · apply sum_le_sum
    intro s _
    let E := A.filter fun w => w.sum = s
    have a : ∀ w ∈ E, legal y w ∧ w.length=i ∧ w.sum=s ∧ slow B w := by
      intro w d
      obtain ⟨u,e⟩ := mem_filter.mp d
      obtain ⟨v,l,_,t⟩ := h w u
      exact ⟨v,l,e,t⟩
    apply le_trans _ (fixed a r f p)
    apply le_of_eq
    apply sum_congr rfl
    intro w d
    rw [(mem_filter.mp d).2]
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

#print axioms width
#print axioms blocks
#print axioms fixed
#print axioms smooth
end
end UnitWord
