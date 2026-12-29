-- Lean 4.30.0-rc2. Uniform finite reserve independent of the cutoff.
import IslandPortFamilyCost
import TreeLate
namespace IslandPortReserve
open GuardSourceTower GuardBloomCost IslandPortReturn Classical
noncomputable section
theorem lowTotal {S : ℕ → Finset ℕ} (u : Fits S) (k H : ℕ) :
    total (low S k) H ≤ ((k+1:ℕ):ℝ) := by
  unfold total
  let A := Finset.range (2^H)
  have b (i) (a : i∈Finset.range H) :
      mass (low S k) i * 2^H ≤ ∑ x∈A, if x%2^(i+1)∈low S k i then (1:ℝ) else 0 := by
    have p : i+1≤H := Finset.mem_range.mp a
    have w := lift (S:=low S k i) ((Finset.filter_subset _ _).trans (u i)) p
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(H-(i+1))=2^H/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel p]]
    exact_mod_cast w
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^H)
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [A,mul_comm,add_mul] : (∑ _x∈A, ((k+1:ℕ):ℝ))≤_)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast cap S k H x

theorem totalCap {S : ℕ → Finset ℕ} (u : Fits S) {b : ℕ → ℝ}
    (p : ∀ i j, i≤j → ∀ x∈S i, ((fiber S i x j).card:ℝ)≤2^(j-i)*b (j-i))
    (a : ∀ i, 0≤b i) (t : Summable b) (H : ℕ) :
    total S H ≤ ∑' i, b i := by
  have point (j : ℕ) : mass S j ≤ ∑ i∈Finset.range (j+1),mass (low S 0) i*b (j-i) := by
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
  have l : (∑ j∈R, ∑ i∈Finset.range (j+1),mass (low S 0) i*b (j-i)) ≤
      ∑ j∈R, ∑ i∈R, if i≤j then mass (low S 0) i*b (j-i) else 0 := by
    apply Finset.sum_le_sum
    intro j m
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i v
      have := Finset.mem_range.mp v
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp m;omega),by omega⟩
    · intro i _ _;exact mul_nonneg (by unfold mass;positivity) (a _)
  apply l.trans
  rw [Finset.sum_comm]
  apply le_trans _ (show total (low S 0) H*(∑' i, b i) ≤ ∑' i, b i by
    exact mul_le_of_le_one_left (tsum_nonneg a) (by simpa using lowTotal u 0 H))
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
  simpa only [Finset.sum_image m] using t.sum_le_tsum
    ((R.filter fun j => i≤j).image (fun j => j-i)) (fun i _ => a i)
#print axioms totalCap
end
end IslandPortReserve
