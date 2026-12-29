import IslandPortKernel

namespace ForestReturn
open GuardSourceTower GuardBloomCost IslandPortReturn Classical IslandPortReserve
noncomputable section

def volume (S : ℕ → Finset ℕ) (i x H : ℕ) : ℝ :=
  ∑ j∈(Finset.range H).filter (fun j => i≤j), ((fiber S i x j).card:ℝ)/2^(j-i)

theorem cap {S : ℕ → Finset ℕ} {C : ℝ} (u : ∀ h, S h⊆Finset.range (2^(h+1)))
    (c : 0≤C) (p : ∀ i, ∀ x∈S i, ∀ H, volume S i x H ≤ C) (H : ℕ) :
    total S H ≤ C := by
  let R := Finset.range H
  have point (j : ℕ) (m : j∈R) : mass S j ≤ ∑ i∈R, if i≤j then
      ∑ x∈low S 0 i, ((fiber S i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0 := by
    have a : S j ⊆ (R.filter (fun i => i≤j)).biUnion
        (fun i => (low S 0 i).biUnion (fun x => fiber S i x j)) := by
      intro y hy
      obtain ⟨i,l,x,t,w⟩ := earliest u hy
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp l)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (h.trans_lt (Finset.mem_range.mp m)),h⟩,
        Finset.mem_biUnion.mpr ⟨x,t,w⟩⟩
    unfold mass
    rw [← Finset.sum_filter,div_le_iff₀ (by positivity),Finset.sum_mul]
    apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card a).trans Finset.card_biUnion_le))
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i v
    have h := (Finset.mem_filter.mp v).2
    apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [show (2:ℝ)^(j+1)=2^(j-i)*2^(i+1) by
      rw [← pow_add,show j-i+(i+1)=j+1 by omega]]
    exact le_of_eq (by field_simp)
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_comm]
  apply le_trans _ (show total (low S 0) H * C ≤ C by
    exact mul_le_of_le_one_left c (by simpa using lowTotal u 0 H))
  unfold total
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_div]
  apply (Finset.sum_le_card_nsmul (low S 0 i) _ (C/2^(i+1)) (fun x hx =>
    div_le_div_of_nonneg_right (p i x (Finset.mem_filter.mp hx).1 H) (by positivity))).trans
  unfold mass
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)
end

open Lean in
run_cmd do
  let n := `ForestReturn.cap
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`IslandPortReturn.earliest, `IslandPortReserve.lowTotal] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReturn
