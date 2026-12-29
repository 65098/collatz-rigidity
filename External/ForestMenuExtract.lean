import ForestMenuLocal

namespace ForestMenuExtract
open Finset Classical ForestMenuLocal ForestMenuEnergy ForestMenuBlocks IslandPortMultiAnchor
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

def Covers (y H : ℕ) (V : Finset ℕ) :=
  V ⊆ StripHarmonic.prior (S K A C Z) H y ∧
  ∀ m : ℕ, 3≤m → (V ∩ Ico (edge m) (edge (m+1))).Nonempty →
    ∃ j c, j∈block (S K A C Z) m y H ∧ (∀ k∈block (S K A C Z) m y H, k≤j) ∧
      c∈C j (W m) (m+1) ∧ ∀ k∈V ∩ Ico (edge m) (edge (m+1)), k≠j →
        hit (Z j (W m) (m+1) c) (W m) (k+1) y

theorem uniform : ∃ L : ℝ, ∀ y H V, Covers K A C Z y H V → ∑ k∈V, weight y k ≤ L := by
  obtain ⟨L,_,f⟩ := ForestMenuBlocks.bound
  refine ⟨L,fun y H V p => ?_⟩
  let g (k : ℕ) := if k∈V then weight y k else 0
  have nn (k) : 0 ≤ g k := by
    unfold g weight StripStopping.fee
    split <;> positivity
  have le (k) : g k ≤ 1 := by
    unfold g weight StripStopping.fee
    split
    · rw [div_le_iff₀ (by positivity),one_mul]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    norm_num
  have localBound (m : ℕ) (a : 3≤m) :
      ∑ k∈Ico (edge m) (edge (m+1)), g k ≤ ((m:ℝ)+2)/2^m := by
    unfold g
    rw [← sum_filter]
    let U := V ∩ Ico (edge m) (edge (m+1))
    have eq : (Ico (edge m) (edge (m+1))).filter (fun k => k∈V) = U := by
      ext; simp [U,and_comm]
    rw [eq]
    by_cases n : U.Nonempty
    · obtain ⟨j,c,hj,mx,hc,hv⟩ := p.2 m a n
      refine extracted a hj mx hc ?_ hv
      intro k hk
      obtain ⟨r,t⟩ := mem_inter.mp hk
      obtain ⟨b,_,s⟩ := mem_filter.mp (p.1 r)
      exact mem_filter.mpr ⟨t,mem_range.mp b,s⟩
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty]
    positivity
  have u := f g nn le localBound H
  have eq : (range H).filter (fun k => k∈V) = V := by
    ext k
    exact mem_filter.trans (and_iff_right_of_imp (fun z => (mem_filter.mp (p.1 z)).1))
  unfold g at u
  rwa [← sum_filter,eq] at u

open Lean in
run_cmd do
  let n := `ForestMenuExtract.uniform
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestMenuBlocks.bound, `ForestMenuLocal.extracted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMenuExtract
