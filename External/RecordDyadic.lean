import RecordShell

/-! A dyadic summation lemma for arbitrary finite cut sets. -/
namespace RecordDyadic
open Finset
noncomputable section

theorem geometric {K : ℕ} {I : Finset ℕ} {q : ℝ}
    (p : 0 ≤ q) (l : q < 1) (u : ∀ i ∈ I, K ≤ i) :
    ∑ i ∈ I, q^i ≤ q^K * (1-q)⁻¹ := by
  have d : Set.InjOn (fun i : ℕ => i-K) ↑I := by
    intro i hi j hj e
    have := u i hi
    have := u j hj
    dsimp at e
    omega
  have s := hasSum_geometric_of_lt_one p l
  have b := s.summable.sum_le_tsum (I.image fun i => i-K) (fun _ _ => pow_nonneg p _)
  rw [sum_image d,s.tsum_eq] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left b (pow_nonneg p K))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [←pow_add,Nat.add_sub_of_le (u i hi)]

theorem blocks {K d : ℕ} {I : Finset ℕ} {q : ℝ}
    (p : 0 ≤ q) (l : q < 1) (r : 0<d) (u : ∀ i ∈ I, d*K ≤ i) :
    ∑ i ∈ I, q^(i/d) ≤ d*(q^K * (1-q)⁻¹) := by
  let A := I.image (fun i => i/d)
  have t : ∀ k ∈ A, K ≤ k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (Nat.le_div_iff_mul_le r).mpr (by rw [mul_comm]; exact u i hi)
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric p l t) (by positivity : (0:ℝ) ≤ d))
  rw [←sum_fiberwise_of_maps_to (g:=fun i => i/d) (t:=A)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  apply sum_le_sum
  intro k _
  have m : I.filter (fun i => i/d=k) ⊆ Ico (k*d) ((k+1)*d) := by
    intro i hi
    have e := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le r).mp e.ge,
      (Nat.div_lt_iff_lt_mul r).mp (by omega)⟩
  apply le_trans (b := ∑ _i ∈ Ico (k*d) ((k+1)*d), q^k)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => pow_nonneg p k))
    exact le_of_eq (sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2]))
  exact le_of_eq (by simp [add_mul])

theorem sum {α : Type} {A : Finset α} {K d : ℕ} {q C : ℝ} (z : α → ℕ)
    (p : 0 ≤ q) (l : q < 1) (r : 0<d) (c : 0 ≤ C)
    (m : ∀ b ∈ A, 2^(d*K) ≤ z b)
    (s : ∀ L : ℕ, ∀ B ⊆ A, (∀ b ∈ B, z b ∈ Q3ShellCount.box L) →
      (∑ b ∈ B, 1/(z b:ℝ)) ≤ C * q^(L/d)) :
    (∑ b ∈ A, 1/(z b:ℝ)) ≤ C * (d*(q^K * (1-q)⁻¹)) := by
  let f := fun b => (z b).log2
  have u : ∀ b ∈ A, 0 < z b := fun b hb => lt_of_lt_of_le (by positivity) (m b hb)
  have h : ∀ i ∈ A.image f, d*K ≤ i := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (Nat.le_log2 (u b hb).ne').mpr (m b hb)
  apply le_trans _ (mul_le_mul_of_nonneg_left (blocks p l r h) c)
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=A.image f) (fun b hb => mem_image_of_mem _ hb),
    mul_sum]
  apply sum_le_sum
  intro i _
  apply s i _ (filter_subset ..)
  intro b hb
  obtain ⟨a,e⟩ := mem_filter.mp hb
  rw [←e]
  have g := (u b a).ne'
  exact mem_Ico.mpr ⟨Nat.log2_self_le g,lt_of_not_ge (fun t =>
    ((Nat.le_log2 g).mpr t).not_gt (Nat.lt_succ_self _))⟩

theorem tail {α : Type} {A : Finset α} {K : ℕ} {C : ℝ} (z : α → ℕ)
    (c : 0 ≤ C) (m : ∀ b ∈ A, 2^(100*K) ≤ z b)
    (s : ∀ L : ℕ, ∀ B ⊆ A, (∀ b ∈ B, z b ∈ Q3ShellCount.box L) →
      (∑ b ∈ B, 1/(z b:ℝ)) ≤ C * (999/1000:ℝ)^(L/100)) :
    (∑ b ∈ A, 1/(z b:ℝ)) ≤ C * 100000 * (999/1000:ℝ)^K := by
  apply (sum z (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num) (by decide) c m s).trans
  norm_num
  exact le_of_eq (by ring)

#print axioms sum
#print axioms tail
end
end RecordDyadic
