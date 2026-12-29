-- Lean 4.30.0-rc2, External/TreeGrid. A first marked ancestor pays for sparse return subtrees.
import TreeGrid
namespace IslandPortReturn
open GuardSourceTower Filter Classical
noncomputable section
def fiber (S : ℕ → Finset ℕ) (i x j : ℕ) :=
  (S j).filter fun y => y%2^(i+1)=x

theorem earliest {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1)))
    {j y : ℕ} (v : y∈S j) :
    ∃ i∈Finset.range (j+1), ∃ x∈low S 0 i, y∈fiber S i x j := by
  let V := (Finset.range (j+1)).filter fun i => y%2^(i+1)∈S i
  have a : V.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (u j v))];exact v⟩⟩
  let i := V.min' a
  have m : i∈V := V.min'_mem a
  obtain ⟨l,w⟩ := Finset.mem_filter.mp m
  refine ⟨i,l,_,Finset.mem_filter.mpr ⟨w,?_⟩,Finset.mem_filter.mpr ⟨v,rfl⟩⟩
  have z : visits S i (y%2^(i+1))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t b
    obtain ⟨p,q⟩ := Finset.mem_filter.mp b
    have h := Finset.mem_range.mp p
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : t+1 ≤ i+1))] at q
    exact h.not_ge (V.min'_le _ (Finset.mem_filter.mpr ⟨Finset.range_mono
      (Finset.mem_range.mp l).le p,q⟩))
  simp [z]

theorem pay {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1)))
    {b : ℕ → ℝ} (s : Summable b)
    (p : ∀ i j, i≤j → ∀ x∈S i, ((fiber S i x j).card:ℝ)≤2^(j-i)*b (j-i)) :
    Summable (mass S) := by
  have r := GuardSourceTower.paid u 0
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    (summable_sum_mul_range_of_summable_norm' r.norm r s.norm s)
  intro j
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
#print axioms pay
end
end IslandPortReturn
