-- Lean 4.30.0-rc2. Uniform sublinear mass on arbitrary q^2 levels, reduced to a fixed prefix lag.
import GuardMassLocal
namespace GuardMassReduce
open GuardMassLocal GuardMissEnergy GuardSourceTower Finset Classical
noncomputable section
def Small (P : Family) := ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ, ∀ T : Finset ℕ, T.card≤q^2 →
    ∑ j∈T, mass P j ≤ B+ε*q
theorem mono {P U : Family} (s : ∀ i,U i ⊆ P i) (p : Small P) : Small U := by
  intro ε e
  obtain ⟨B,b,h⟩ := p ε e
  refine ⟨B,b,fun q T u => ?_⟩
  exact (sum_le_sum fun i _ => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (s i))) (show (0:ℝ) ≤ 2^(i+1) by positivity)).trans (h q T u)

theorem join {P U : Family} (p : Small P) (u : Small U) :
    Small (fun i => P i ∪ U i) := by
  intro ε e
  obtain ⟨B,b,h⟩ := p (ε/2) (by positivity)
  obtain ⟨C,c,g⟩ := u (ε/2) (by positivity)
  refine ⟨B+C,by positivity,fun q T v => ?_⟩
  apply le_trans _ ((add_le_add (h q T v) (g q T v)).trans (le_of_eq (by ring)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)
theorem union {ι : Type} (F : ι → Family) (T : Finset ι)
    (s : ∀ a∈T, Small (F a)) : Small (fun i => T.biUnion fun a => F a i) := by
  induction T using Finset.induction_on with
  | empty =>
    intro ε e
    refine ⟨0,le_rfl,fun q A _ => ?_⟩
    simp [mass];positivity
  | @insert a T h ih =>
    simp_rw [biUnion_insert]
    exact join (s a (mem_insert_self _ _)) (ih (fun b t => s b (mem_insert_of_mem t)))
variable (P : Family)
def pair (d j : ℕ) := (P j).filter fun y => d≤j ∧ y%2^(j-d+1)∈P (j-d)
def frequent (W j : ℕ) := (Ico 1 (W+1)).biUnion fun d => pair P d j
theorem cover (W j : ℕ) : P j ⊆ rareAt P W 0 j ∪ frequent P W j := by
  intro y h
  by_cases z : (past P W j y).Nonempty
  · obtain ⟨i,l⟩ := z
    obtain ⟨m,v⟩ := mem_filter.mp l
    obtain ⟨r,b⟩ := mem_filter.mp m
    have := mem_range.mp r
    exact mem_union_right _ (mem_biUnion.mpr ⟨j-i,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨h,by omega,by rwa [show j-(j-i)=i by omega]⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨h,by simp [not_nonempty_iff_eq_empty.mp z]⟩)

theorem reduce (s : ∀ j, P j ⊆ DepthPool.pool j) :
    Small P ↔ ∀ d : ℕ, 0<d → Small (pair P d) := by
  refine ⟨fun t d _ => mono (fun _ => filter_subset _ _) t,?_⟩
  intro a ε e
  obtain ⟨C,c,h⟩ := sparse
  obtain ⟨w,l⟩ := exists_nat_gt (10*C/ε)
  have p := (div_lt_iff₀ e).mp l
  have r : (0:ℝ)<w := lt_trans (by positivity : (0:ℝ)<10*C/ε) l
  have b : Small (frequent P (w^2)) := union (pair P) _ (fun d m => a d (mem_Ico.mp m).1)
  obtain ⟨B,u,v⟩ := b (ε/2) (by positivity)
  refine ⟨1+B,by positivity,fun q T t => ?_⟩
  have z := h P s w 0 q (by exact_mod_cast r) T t
  rw [Nat.cast_zero] at z
  have m : ∑ j∈T, mass (rareAt P (w^2) 0) j ≤ 1+ε/2*q := by
    apply le_of_mul_le_mul_left _ r
    linarith only [z,mul_le_mul_of_nonneg_right p.le (Nat.cast_nonneg (α:=ℝ) q)]
  apply le_trans _ ((add_le_add m (v q T t)).trans (le_of_eq (by ring)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card (cover P (w^2) j)).trans (card_union_le _ _))) (by positivity)
#print axioms reduce
end
end GuardMassReduce
