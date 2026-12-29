import TimedDensity
namespace TimedShell
open Finset Classical TimedDensity Erdos1135
noncomputable section

def initial (M : ℕ) := (range M).filter fun x => x ∈ fast
def shell (M : ℕ) := (range M).filter fun i => M+i ∈ fast

theorem lower : ∃ c L : ℕ, 0<c ∧ ∀ X ≥ L, X ≤ c*(initial X).card := by
  obtain ⟨δ,h,L,t⟩ := positive
  obtain ⟨c,p⟩ := exists_nat_gt (1/δ)
  have w := (div_lt_iff₀ h).mp p
  have k : 0<c := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<1/δ) p)
  refine ⟨c,L,k,?_⟩
  intro X l
  have a := t X l
  unfold Terras.natCount at a
  rw [Nat.count_eq_card_filter_range] at a
  have u : (X:ℝ) ≤ (c:ℝ)*↑(initial X).card := by
    unfold initial
    linarith only [mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg (α:=ℝ) X),
      mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) c)]
  exact_mod_cast u

theorem twice {x : ℕ} (h : x ∈ fast) : 2*x ∈ fast := by
  obtain ⟨p,t,l,g⟩ := h
  refine ⟨by omega,t+1,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),Nat.cast_add,Nat.cast_one]
    linarith only [l,Real.log_two_gt_d9]
  · rw [Function.iterate_succ_apply,CollatzDensity.ordinaryStep,show TriplePath.C (2*x) = x by
      simp [TriplePath.C]]
    exact g

theorem lift {x : ℕ} (h : x ∈ fast) (j : ℕ) : 2^j*x ∈ fast := by
  induction j with
  | zero => simpa
  | succ j ih => rw [pow_succ',mul_assoc];exact twice ih

theorem window {M x k : ℕ} (h : x ∈ fast) (u : x < 2*M) (p : M ≤ 2^k*x) :
    ∃ j ≤ k, ∃ i ∈ shell M, (M+i)/2^j = x := by
  obtain ⟨j,q,l⟩ := FloorUnion.least (P:=fun j => M ≤ 2^j*x) ⟨k,p⟩
  have a : 2^j*x < 2*M := by
    cases j with
    | zero => simpa
    | succ j =>
      have f : 2^j*x < M := by
        by_contra! t
        have := l j t
        omega
      rw [pow_succ',mul_assoc]
      omega
  refine ⟨j,l k p,2^j*x-M,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
  · rw [Nat.add_sub_of_le q];exact lift h j
  · rw [Nat.add_sub_of_le q,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem cover (M k : ℕ) : (initial (2*M)).card ≤ M/2^k + (k+1)*(shell M).card := by
  let f := fun z : ℕ × ℕ => (M+z.2)/2^z.1
  let S := (range (k+1)) ×ˢ shell M
  have g : initial (2*M) ⊆ Icc 1 (M/2^k) ∪ S.image f := by
    intro x h
    obtain ⟨u,e⟩ := mem_filter.mp h
    by_cases p : M ≤ 2^k*x
    · obtain ⟨j,b,i,t,y⟩ := window e (mem_range.mp u) p
      exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_product.mpr
        ⟨mem_range.mpr (by omega),t⟩,y⟩)
    · exact mem_union_left _ (mem_Icc.mpr ⟨e.1,(Nat.le_div_iff_mul_le
        (Nat.two_pow_pos k)).mpr (by rw [mul_comm];omega)⟩)
  apply (card_le_card g).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · simp
  · apply card_image_le.trans
    simp [S]

theorem density : ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, M ≤ D*(shell M).card := by
  obtain ⟨c,L,p,h⟩ := lower
  refine ⟨c*(c+1),L,by positivity,?_⟩
  intro M l
  have e := (h (2*M) (by omega)).trans (Nat.mul_le_mul_left c (cover M c))
  have u := (Nat.mul_le_mul_right (M/2^c) (Nat.lt_two_pow_self (n:=c)).le).trans
    (Nat.mul_div_le M (2^c))
  rw [mul_add,←mul_assoc] at e
  omega
#print axioms density
end
end TimedShell
