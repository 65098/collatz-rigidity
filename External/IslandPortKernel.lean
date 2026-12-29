-- Lean 4.30.0-rc2. Uniform row budgets can depend arbitrarily on the prefix length.
import IslandPortReserve
namespace IslandPortKernel
open GuardSourceTower GuardBloomCost IslandPortReturn Classical IslandPortReserve
noncomputable section
def Budget (b : ℕ → ℕ → ℝ) (C : ℝ) :=
  0≤C ∧ (∀ i n, 0≤b i n) ∧ ∀ i (U : Finset ℕ), ∑ n∈U, b i n ≤ C
theorem cap {S : ℕ → Finset ℕ} (u : Fits S) {b : ℕ → ℕ → ℝ} {C : ℝ}
    (p : ∀ i j, i≤j → ∀ x∈S i, ((fiber S i x j).card:ℝ)≤2^(j-i)*b i (j-i))
    (z : Budget b C) (H : ℕ) :
    total S H ≤ C := by
  have point (j : ℕ) : mass S j ≤ ∑ i∈Finset.range (j+1),mass (low S 0) i*b i (j-i) := by
    have a : S j ⊆ (Finset.range (j+1)).biUnion
        (fun i => (low S 0 i).biUnion (fun x => fiber S i x j)) := by
      intro y m
      obtain ⟨i,l,x,t,w⟩ := earliest u m
      exact Finset.mem_biUnion.mpr ⟨i,l,Finset.mem_biUnion.mpr ⟨x,t,w⟩⟩
    unfold mass
    rw [div_le_iff₀ (by positivity),Finset.sum_mul]
    apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card a).trans Finset.card_biUnion_le))
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i v
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp v)
    apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply (Finset.sum_le_card_nsmul _ _ _ (fun x t => p i j h x (Finset.mem_filter.mp t).1)).trans
    rw [nsmul_eq_mul,show (2:ℝ)^(j+1)=2^(i+1)*2^(j-i) by
      rw [← pow_add,show i+1+(j-i)=j+1 by omega]]
    exact le_of_eq (by field_simp;exact mul_comm _ _)
  let R := Finset.range H
  apply le_trans (Finset.sum_le_sum (s:=R) (fun j _ => point j))
  have l : (∑ j∈R, ∑ i∈Finset.range (j+1),mass (low S 0) i*b i (j-i)) ≤
      ∑ j∈R, ∑ i∈R, if i≤j then mass (low S 0) i*b i (j-i) else 0 := by
    apply Finset.sum_le_sum
    intro j m
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i v
      have := Finset.mem_range.mp v
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp m;omega),by omega⟩
    · intro i _ _;exact mul_nonneg (by unfold mass;positivity) (z.2.1 _ _)
  apply l.trans
  rw [Finset.sum_comm]
  apply le_trans _ (show total (low S 0) H*(C) ≤ C by
    exact mul_le_of_le_one_left z.1 (by simpa using lowTotal u 0 H))
  unfold total
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by unfold mass;positivity)
  have m : Set.InjOn (fun j : ℕ => j-i) ↑(R.filter fun j => i≤j) := by
    intro j p k q e
    have := (Finset.mem_filter.mp p).2
    have := (Finset.mem_filter.mp q).2
    dsimp at e;omega

  simpa only [Finset.sum_image m] using z.2.2 i
    ((R.filter fun j => i≤j).image (fun j => j-i))

def kernel (R : ℕ → ℕ) (i n : ℕ) : ℝ :=
  ((R i:ℝ)+1)/(((R i:ℝ)+1+n)*((R i:ℝ)+1+(n:ℝ)+1))

theorem valid (R : ℕ → ℕ) : Budget (kernel R) 1 := by
  refine ⟨by norm_num, fun i n => by unfold kernel; positivity, fun i U => ?_⟩
  let t := (R i:ℝ)+1
  have tp : 0<t := by unfold t;positivity
  have eq (d : ℕ) : ∑ n∈Finset.range d, kernel R i n = 1-t/(t+d) := by
    induction d with
    | zero => simp [tp.ne']
    | succ d ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      change 1-t/(t+d)+t/((t+d)*(t+d+1))=_
      rw [← add_assoc t];field_simp;ring
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show U ⊆ Finset.range (U.sup id+1) from fun n p =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) p)))
    (fun n _ _ => by unfold kernel; positivity))
  rw [eq]
  exact sub_le_self _ (by positivity)
#print axioms cap
#print axioms valid
end
end IslandPortKernel
