import FloorColorHarmonic

namespace FloorColor
open Classical Finset Q3ShellCount CrossScale
noncomputable section
variable {k u h : ℕ} {A : Finset ℕ} {P : ℕ → Prop} {p : ℝ}

theorem sparse (a : 0<k)
    (q : ∀ j ∈ Ico (k-1) (k+u), ((box j).filter P).card ≤ p*2^j) :
    mass P k u ≤ ((u:ℝ)+1)*p := by
  let Z := (Ico (2^(k-1)) (2^(k+u))).filter P
  have m (z) (hz : z ∈ Z) : z.log2 ∈ Ico (k-1) (k+u) ∧ z ∈ (box z.log2).filter P := by
    obtain ⟨b,c⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := mem_Ico.mp b
    have d := ((Nat.two_pow_pos _).trans_le l).ne'
    exact ⟨mem_Ico.mpr ⟨(Nat.le_log2 d).mpr l,(Nat.log2_lt d).mpr r⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.log2_self_le d,Nat.lt_log2_self⟩,c⟩⟩
  change (∑ z ∈ Z, (1:ℝ)/z) ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=Ico (k-1) (k+u))
    (fun z hz => (m z hz).1)]
  apply le_trans (b:=∑ _j ∈ Ico (k-1) (k+u), p)
  · apply sum_le_sum
    intro j hj
    have v : Z.filter (fun z => z.log2=j) ⊆ (box j).filter P := by
      intro z hz
      obtain ⟨e,rfl⟩ := mem_filter.mp hz
      exact (m z e).2
    apply le_trans (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => by positivity))
    apply le_trans (b:=∑ _z ∈ (box j).filter P, (1:ℝ)/2^j)
    · exact sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hz).1).1)
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact q j hj
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show k+u-(k-1)=u+1 by omega]
  simp

theorem countSparse (a : 3≤k) (l : k≤h) (r : 0<u)
    (q : ∀ b ∈ A, b ∈ box h ∧ b%2=1 ∧ b%3≠0 ∧ ∀ t≤10*h, P (run b t))
    (g : ∀ j ∈ Ico (k-1) (k+u), ((box j).filter P).card ≤ p*2^j) :
    (A.card : ℝ) ≤ cost u (((u:ℝ)+1)*p) * 2^h := by
  have pc := RecordAntichain.C_pos
  apply (bound a l r q).trans
  unfold cost
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (sparse (by omega) g) le_rfl) (by positivity))) (by positivity)

theorem harmonicSparse (a : 3≤k) (l : k≤h)
    (q : ∀ b ∈ A, 2^k ≤ b ∧ b < 2^(h+1) ∧ b%2=1 ∧ b%3≠0 ∧ ∀ t≤10*h, P (run b t))
    (g : ∀ j ∈ Ico (k-1) (k+u), ((box j).filter P).card ≤ p*2^j) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ ((8:ℝ)*h+1)*(2*RecordAntichain.C)*
      (((u:ℝ)+1)*p+1000*(999/1000:ℝ)^u) := by
  have pc := RecordAntichain.C_pos
  apply (harmonic (u:=u) a l q).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (sparse (by omega) g) le_rfl) (by positivity)

#print axioms sparse
#print axioms countSparse
#print axioms harmonicSparse
end
end FloorColor
