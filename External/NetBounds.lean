import NetCount
namespace NetBounds
open Finset Classical CrossScale NetCount NetSum Filter Topology
noncomputable section
variable {P : ℕ → Prop} {ε : ℝ}

theorem linear (h : ∀ x, P (T x) ↔ P x) (v : 0<ε) :
    ∃ K : ℝ, ∀ N : ℕ, (6*net P-2*ε)*N-K ≤ num P N ∧
      num P N ≤ (8*net P+2*ε)*N+K := by
  have s := sign h
  have y : Tendsto (fun n : ℕ => ε*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop v
  obtain ⟨L,u⟩ := eventually_atTop.1 ((interval h v).and
    (y.eventually (eventually_ge_atTop (3+18*net P))))
  refine ⟨(1+6*net P)*(4*L:ℝ),?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases a : N ≤ 4*L
    · have q : (N:ℝ) ≤ 4*L := by exact_mod_cast a
      obtain ⟨f,g⟩ := rangeBound P N
      constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) L]
    let n := N/4
    have w : L ≤ n := by unfold n;omega
    obtain ⟨⟨f,g⟩,r⟩ := u n w
    have c := ih (3*n) (by unfold n;omega)
    have d : 4*n ≤ N := by unfold n;omega
    have k : (N:ℝ) - 4*n ≤ 3 := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show N ≤ 3+4*n by unfold n;omega)
    have j : 4*(n:ℝ) ≤ N := by exact_mod_cast d
    obtain ⟨i,o⟩ := pad P d
    rw [Nat.cast_sub d] at o
    push_cast at c o
    constructor
    · linarith only [i,c.1,r,f,mul_le_mul_of_nonneg_left k s,mul_le_mul_of_nonneg_left j v.le]
    linarith only [o,k,c.2,r,g,s,mul_le_mul_of_nonneg_left j s,mul_le_mul_of_nonneg_left j v.le]

theorem density (h : ∀ x, P (T x) ↔ P x) (v : 0<ε) :
    ∀ᶠ N : ℕ in atTop, 6*net P-ε < num P N/N ∧ num P N/N < 8*net P+ε := by
  obtain ⟨K,u⟩ := linear h (show 0<ε/4 by positivity)
  have y : Tendsto (fun N : ℕ => ε/2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [y.eventually (eventually_gt_atTop K),eventually_gt_atTop 0] with N g p
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [g,(u N).1,(u N).2]
#print axioms density
end
end NetBounds
