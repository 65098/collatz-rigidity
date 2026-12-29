import UnitWordSmooth

/-! Counting endpoints in selected congruence classes for a common odd and
shortcut clock. The modulus need not be a power of three. -/
namespace CapResidue
open Finset UnitWord
noncomputable section

variable {n d y M L W : ℕ} {C : ℝ} {A : Finset (List ℕ)}

theorem count (E : Finset ℕ)
    (h : ∀ w ∈ A, legal y w ∧ w.sum=d)
    (b : ∀ w ∈ A, L ≤ endpoint y w ∧ endpoint y w ≤ L+W) :
    (A.filter fun w => endpoint y w % M ∈ E).card ≤ (W/M+1)*E.card := by
  rw [← card_range (W/M+1),←card_product]
  apply card_le_card_of_injOn (fun w => ((endpoint y w-L)/M,endpoint y w%M))
  · intro w hw
    obtain ⟨a,u⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_iff_le_add'.mpr (b w a).2))),u⟩
  intro v hv w hw t
  have av := (mem_filter.mp hv).1
  have aw := (mem_filter.mp hw).1
  obtain ⟨p,q⟩ := Prod.mk.inj t
  have s : (endpoint y v-L)%M = (endpoint y w-L)%M :=
    Nat.ModEq.sub_right (b v av).1 (b w aw).1 (show endpoint y v ≡ endpoint y w [MOD M] from q)
  have u := Nat.mod_add_div (endpoint y v-L) M
  rw [p,s,Nat.mod_add_div] at u
  apply UnitWord.injOn h av aw
  have := (b v av).1
  have := (b w aw).1
  omega

theorem interval (E : Finset ℕ) (m : 0<M)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ w.sum=d)
    (b : ∀ w ∈ A, L ≤ endpoint y w ∧ endpoint y w ≤ L+W)
    (r : factor n d * W ≤ C) :
    (∑ w ∈ A with endpoint y w % M ∈ E, factor n d) ≤ E.card * (C/M + factor n d) := by
  have a := count (M:=M) (d:=d) E (fun w hw => ⟨(h w hw).1,(h w hw).2.2⟩) b
  have p : 0 < (M:ℝ) := by exact_mod_cast m
  have s : ((W/M:ℕ):ℝ)*M ≤ W := by exact_mod_cast Nat.div_mul_le_self W M
  have u := (mul_le_mul_of_nonneg_left s (factor_pos n d).le).trans r
  have v : ((W/M:ℕ):ℝ) * factor n d ≤ C/M := by
    rw [le_div_iff₀ p]
    exact le_trans (by apply le_of_eq;ring) u
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (factor_pos n d).le) ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (E.card:ℝ),mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left v _) (by positivity)

theorem gap (E : Finset ℕ) (m : 0<M) (c : 0≤C)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ w.sum=d ∧
      0 ≤ (y:ℝ)-factor n d * endpoint y w ∧ (y:ℝ)-factor n d * endpoint y w ≤ C) :
    (∑ w ∈ A with endpoint y w % M ∈ E, factor n d) ≤ E.card * (C/M + factor n d) := by
  rcases A.eq_empty_or_nonempty with e|a
  · rw [e,filter_empty,sum_empty]
    exact mul_nonneg (by positivity) (add_nonneg (div_nonneg c (by positivity)) (factor_pos ..).le)
  obtain ⟨u,b,s⟩ := exists_min_image A (endpoint y) a
  obtain ⟨v,t,k⟩ := exists_max_image A (endpoint y) a
  have l := s v t
  apply interval (L:=endpoint y u) (W:=endpoint y v - endpoint y u) E m
    (fun w hw => ⟨(h w hw).1,(h w hw).2.1,(h w hw).2.2.1⟩)
  · intro w hw
    rw [Nat.add_sub_of_le l]
    exact ⟨s w hw,k w hw⟩
  rw [Nat.cast_sub l]
  linarith only [(h u b).2.2.2.2,(h v t).2.2.2.1]

theorem slow_bound {B : ℕ} (E : Finset ℕ) (m : 0<M)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ w.sum=d ∧ slow B w) :
    (∑ w ∈ A with endpoint y w % M ∈ E, factor n d) ≤
      E.card * (4*(2:ℝ)^B/M + factor n d) := by
  apply gap E m (by positivity)
  intro w hw
  obtain ⟨p,l,s,r⟩ := h w hw
  have a := UnitWord.gap p r
  rw [l,s] at a
  exact ⟨p,l,s,a.1,a.2.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))⟩

#print axioms count
#print axioms interval
#print axioms gap
#print axioms slow_bound
end
end CapResidue
