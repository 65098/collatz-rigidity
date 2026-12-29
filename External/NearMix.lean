import RecordBound

/-! Prefix control by an affine displacement budget, with tunable linear
precision at each depth. Only legal inverse words pay for the displacement. -/
namespace NearMix
open Finset UnitWord StreamEdge UnitBudgetWords SyracuseBalance Classical
noncomputable section

def k (L i : ℕ) := i/(16*L)

def err (j : ℕ) : ℝ := if j=0 then 2 else SyracuseSmooth.err j

def good (L y i : ℕ) (D : ℝ) (w : List ℕ) : Prop :=
  0 ≤ (y:ℝ)-factor i w.sum * endpoint y w ∧
  (y:ℝ)-factor i w.sum * endpoint y w ≤ D ∧ factor i w.sum * 3^(1+k L (i+1)) ≤ D

def admissible (L y i : ℕ) (D : ℝ) (A : Finset (List ℕ)) : Prop :=
  ∀ w ∈ A, w.length=i ∧ (∀ z ∈ w, 0<z) ∧
    ∀ j, 1 ≤ j → j ≤ i → legal y (w.take j) → good L y j D (w.take j)

variable {L y i d : ℕ} {D : ℝ} {A : Finset (List ℕ)}

theorem fixed (p : 0 ≤ D)
    (a : ∀ w ∈ A, legal y w ∧ w.sum=d ∧ good L y i D w)
    {f : ℕ → ℝ} (g : Function.Periodic f (3^(1+k L (i+1)))) (b : ∀ z, 0 ≤ f z) :
    (∑ w ∈ A, factor i d * f (endpoint y w)) ≤ 2*D*mean (1+k L (i+1)) f := by
  let q := 1+k L (i+1)
  have m : 0 ≤ ∑ z ∈ range (3^q), f z := sum_nonneg (fun _ _ => b _)
  rcases A.eq_empty_or_nonempty with e|t
  · rw [e,sum_empty]
    exact mul_nonneg (by positivity) (div_nonneg m (by positivity))
  obtain ⟨u,hu,l⟩ := exists_min_image A (endpoint y) t
  obtain ⟨v,hv,r⟩ := exists_max_image A (endpoint y) t
  let W := endpoint y v - endpoint y u
  have h : ∀ w ∈ A, endpoint y u ≤ endpoint y w ∧ endpoint y w ≤ endpoint y u+W := by
    intro w hw
    rw [show endpoint y u + W = endpoint y v from Nat.add_sub_of_le (l v hv)]
    exact ⟨l w hw,r w hw⟩
  have c := UnitWord.periodic (y:=y) (s:=d)
    (fun w hw => ⟨(a w hw).1,(a w hw).2.1⟩) h q (fun z : Z q => f z.val) (fun z => b z.val)
  change Function.Periodic f (3^q) at g
  simp only [ZMod.val_natCast,g.map_mod_nat,sum_zmod] at c
  obtain ⟨_,e,_,s,z⟩ := a u hu
  obtain ⟨_,j,n,_,_⟩ := a v hv
  rw [e] at s z
  rw [j] at n
  have t₁ : factor i d * W ≤ D := by
    rw [show (W:ℝ) = (endpoint y v:ℝ)-endpoint y u from Nat.cast_sub (l v hv)]
    linarith only [s,n]
  have t₂ : (((W/3^q : ℕ) : ℝ)) * 3^q ≤ W := by
    exact_mod_cast Nat.div_mul_le_self W (3^q)
  have t₃ : factor i d * (((W/3^q : ℕ) : ℝ)+1) ≤ 2*D / 3^q := by
    change factor i d * 3^q ≤ D at z
    rw [le_div_iff₀ (by positivity)]
    linarith only [z,t₁,mul_le_mul_of_nonneg_left t₂ (factor_pos i d).le]
  rw [←mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left c (factor_pos i d).le)
  rw [←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right t₃ m)
  change _ ≤ 2*D*((∑ z ∈ range (3^q), f z)/3^q)
  exact le_of_eq (by ring)

theorem diff {m q : ℕ} (b : m ≤ q) :
    mean q (fun z => |rho q z - rho m z|) ≤ err m := by
  rw [err]
  split
  · next e =>
    subst m
    have a : mean q (fun z => |rho q z - rho 0 z|) ≤
        mean q (rho q) + (∑ _z ∈ range (3^q), (1:ℝ))/3^q := by
      unfold mean
      rw [←add_div,←sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro z _
      rw [PeriodPath.init]
      exact abs_le.mpr ⟨by linarith only [StreamEdge.pos q z],by linarith⟩
    rw [sum_const,card_range,nsmul_eq_mul,rho_mean] at a
    push_cast at a
    rw [mul_one,div_self (by positivity)] at a
    exact a.trans (by norm_num)
  · exact mean_diff (by omega) b

theorem fixed_mix (p : 0 ≤ D)
    (a : ∀ w ∈ A, w.length=i ∧ w.sum=d ∧ (legal y w → good L y i D w)) :
    |op A (rho (1+k L (i+1))) y - op A (rho (k L i)) y| ≤ 2*D*err (k L i) := by
  let q := 1+k L (i+1)
  let f := fun z => |rho q z - rho (k L i) z|
  have b : k L i ≤ q := (Nat.div_le_div_right (Nat.le_succ i)).trans (Nat.le_add_left ..)
  have g : Function.Periodic f (3^q) := by
    intro x
    unfold f
    rw [rho_period q x,rho_period_of_le b x]
  let E := A.filter (legal y)
  have m : ∀ w ∈ E, legal y w ∧ w.sum=d ∧ good L y i D w := by
    intro w hw
    obtain ⟨u,t⟩ := mem_filter.mp hw
    exact ⟨t,(a w u).2.1,(a w u).2.2 t⟩
  have z := fixed p m g (fun z => abs_nonneg _)
  apply le_trans _ (z.trans (mul_le_mul_of_nonneg_left (diff b) (by positivity)))
  unfold op
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  unfold E
  rw [sum_filter]
  apply sum_le_sum
  intro w hw
  unfold kernel
  split
  · rw [←mul_sub,abs_mul,abs_of_pos (factor_pos ..),(a w hw).1,(a w hw).2.1]
  simp

theorem mix (p : 0 ≤ D)
    (a : ∀ w ∈ A, w.length=i ∧ w.sum ≤ 10*i ∧ (legal y w → good L y i D w)) :
    |op A (rho (1+k L (i+1))) y - op A (rho (k L i)) y| ≤
      (10*(i:ℝ)+1) * (2*D*err (k L i)) := by
  have m : ∀ w ∈ A, w.sum ∈ range (10*i+1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (a w hw).2.1)
  unfold op
  rw [←sum_sub_distrib,←sum_fiberwise_of_maps_to (g:=List.sum) m]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _d ∈ range (10*i+1), 2*D*err (k L i))
  · apply sum_le_sum
    intro s _
    rw [sum_sub_distrib]
    apply fixed_mix (d:=s) p
    intro w hw
    obtain ⟨u,t⟩ := mem_filter.mp hw
    exact ⟨(a w u).1,t,(a w u).2.2⟩
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_rfl

#print axioms fixed
#print axioms fixed_mix
#print axioms mix
end
end NearMix
