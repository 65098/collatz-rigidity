import ResidueHarmonic
namespace ResidueAverage
open Finset Classical NearLanding NearSites ResidueLoad ResidueBand ResidueBudget
open ResidueImage ResidueHarmonic SyracuseSmooth
noncomputable section
variable {k n D C M Q m c : ℕ} {J : ℕ → ℕ}

def loss (M Q m : ℕ) : ℝ := 200/((M:ℝ)*M)+(2*M+2)*(1/(Q:ℝ)+4*err m)

theorem cleanTotal (d : k*k+k ≤ n) (v : n ≤ 2*(k*k)) (p : 0 < k)
    (u : M ≤ k) (a : 0 < M) (q : 0 < Q) (g : 1 ≤ m) :
    total (clean n k D C J) n k ≤ ((k:ℝ)+1)*loss M Q m +
      2*3^m*mass n k D C J M Q m := by
  have sz : ((cuts n k).card:ℝ) = k+1 := by
    exact_mod_cast (show (cuts n k).card = k+1 by unfold cuts;rw [Nat.card_Icc];omega)
  have j : ((band n k M).card:ℝ) ≤ (2*M+2)*((k:ℝ)+1) := by exact_mod_cast width n k M
  apply (estimate (bounded n k D C J) v p a q g).trans
  rw [sz]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (compare d u) (by positivity))
  unfold loss
  rw [mul_add ((k:ℝ)+1),mul_left_comm ((k:ℝ)+1) (2*M+2:ℝ),←mul_assoc (2*M+2:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right j (by unfold err SyracuseSmooth.C;positivity))

theorem best (d : k*k+k ≤ n) (v : n ≤ 2*(k*k)) (p : 0 < k)
    (u : M ≤ k) (a : 0 < M) (q : 0 < Q) (g : 1 ≤ m) :
    ∃ b ∈ cuts n k, ((FluxRemainder.rest n k (J b) b D C).card:ℝ)/2^b ≤
      2/(2:ℝ)^k + loss M Q m + 2*3^m*mass n k D C J M Q m / ((k:ℝ)+1) := by
  have sz : (cuts n k).card = k+1 := by unfold cuts;rw [Nat.card_Icc];omega
  let f := fun b => ((clean n k D C J b).card:ℝ)/2^b
  obtain ⟨b,B,w⟩ := exists_min_image (cuts n k) f (card_pos.mp (by omega))
  have h := (sum_le_sum (s:=cuts n k) w).trans (cleanTotal d v p u a q g)
  rw [sum_const,nsmul_eq_mul,sz,Nat.cast_add,Nat.cast_one] at h
  have e : f b ≤ loss M Q m + 2*3^m*mass n k D C J M Q m / ((k:ℝ)+1) := by
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [h]
  have t := (mem_Icc.mp B).1
  have x : ∀ z ∈ FluxRemainder.rest n k (J b) b D C, z ≤ 2^b := fun z Z =>
    (mem_Icc.mp (mem_filter.mp (FluxSites.sub _ _ _ _ _ _ (mem_filter.mp Z).1)).1).2
  have l : ((FluxRemainder.rest n k (J b) b D C).card:ℝ) ≤
      (clean n k D C J b).card+2*2^(b-k) := by
    unfold clean
    exact_mod_cast ResidueDecode.trim (k:=k) _ x
  have eq : 2*(2:ℝ)^(b-k)/2^b = 2/(2:ℝ)^k := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
  refine ⟨b,B,(div_le_div_of_nonneg_right l (by positivity)).trans ?_⟩
  rw [add_div,eq,add_comm,add_assoc]
  exact add_le_add le_rfl e

theorem upper {A H : ℕ} (d : k*k+k ≤ n) (v : n ≤ 2*(k*k)) (p : 0 < k)
    (u : M ≤ k) (g : Good c M Q m) (o : 0 < c)
    (a : 0 < A) (l : 225*A ≤ k) (z : ∀ b ∈ cuts n k, J b ≤ H)
    (h : 2*A*2^(100*n-k) ≤ H) :
    ∃ b ∈ cuts n k, ((FluxCertificate.left n k H b D C).card:ℝ)/2^b ≤
      2/(A:ℝ) + 2/(2:ℝ)^k + 1/(2*c:ℝ) +
        2*3^m*mass n k D C J M Q m / ((k:ℝ)+1) := by
  obtain ⟨a₁,q,g₁,e⟩ := g
  obtain ⟨b,B,w⟩ := best (D:=D) (C:=C) (J:=J) d v p u a₁ q g₁
  obtain ⟨r,t⟩ := mem_Icc.mp B
  have y := (Nat.mul_le_mul_left (2*A) (Nat.pow_le_pow_right (by decide : 0<2) t)).trans h
  have f : 2 ≤ H := (Nat.le_mul_of_pos_right _ (show 0 < A*2^b by positivity)).trans
    (by rw [←mul_assoc];exact y)
  have sub : FluxRemainder.rest n k H b D C ⊆ FluxRemainder.rest n k (J b) b D C := by
    intro x X
    obtain ⟨s,i,j⟩ := mem_filter.mp X
    exact mem_filter.mpr ⟨s,i,fun v => j (HeightGain.monoHeight (z b B) v)⟩
  have h₁ := (FluxRemainder.scaled (n:=n) (k:=k) (D:=D) (C:=C) f y (by omega)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left A (card_le_card sub)) _)
  have h₂ : ((FluxCertificate.left n k H b D C).card:ℝ)/2^b ≤
      2/(A:ℝ) + ((FluxRemainder.rest n k (J b) b D C).card:ℝ)/2^b := by
    rw [←sub_le_iff_le_add,←sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have i : (A:ℝ)*(FluxCertificate.left n k H b D C).card ≤
        (A:ℝ)*(FluxRemainder.rest n k (J b) b D C).card + 2*2^b := by exact_mod_cast h₁
    linarith only [i]
  have h₃ : loss M Q m ≤ 1/(2*c:ℝ) := by rw [le_div_iff₀ (by positivity),mul_comm];exact e
  exact ⟨b,B,by linarith only [h₂,h₃,w]⟩
#print axioms upper
end
end ResidueAverage
