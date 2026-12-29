import ForestMenuWeight
import ForestMenuBlocks
import ForestMenuEnergy

namespace ForestMenuLocal
open Finset Classical ForestMenuEnergy ForestMenuBlocks IslandPortMultiAnchor StripStopping
noncomputable section

def block (P : ℕ → Finset ℕ) (m y H : ℕ) :=
  (Ico (edge m) (edge (m+1))).filter fun k => k < H ∧ y%2^(k+1)∈P k

def weight (y k : ℕ) : ℝ := 1 / fee k (y%2^(k+1))

theorem weight_nonneg (y k : ℕ) : 0 ≤ weight y k := by unfold weight fee; positivity

variable {K : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ}
variable {C : ℕ → ℕ → ℕ → Finset ℕ} {Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table}
variable {m y H j c : ℕ}

theorem extracted (a : 3≤m) (hj : j∈block (S K A C Z) m y H)
    (mx : ∀ k∈block (S K A C Z) m y H, k≤j) (hc : c∈C j (W m) (m+1))
    {V : Finset ℕ} (sub : V ⊆ block (S K A C Z) m y H)
    (hv : ∀ k∈V, k≠j → hit (Z j (W m) (m+1) c) (W m) (k+1) y) :
    ∑ k∈V, weight y k ≤ ((m:ℝ)+2)/2^m := by
  obtain ⟨w,e,t⟩ := params a
  obtain ⟨o,_,z⟩ := mem_filter.mp hj
  obtain ⟨u,b⟩ := mem_Ico.mp o
  have bp : 0<B m := Nat.two_pow_pos m
  let R := Z j (W m) (m+1) c
  let r := y%2^(j+1)
  let U := ForestMenuWeight.visits (S K A C Z) j r (W m) (B m) R
  have cost := ForestMenuWeight.bound (large K A C Z) (Nat.mod_lt _ (Nat.two_pow_pos _))
    (mem_sdiff.mp z).2 w (b.le.trans t) (Nat.succ_pos m) hc bp
  have incl : V.erase j ⊆ U := by
    intro k v
    obtain ⟨ne,p⟩ := mem_erase.mp v
    have l := mx k (sub p)
    obtain ⟨i,_,g⟩ := mem_filter.mp (sub p)
    have same (n : ℕ) (h : n ≤ k+1) : r%2^n=y%2^n :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),e.trans_le (mem_Ico.mp i).1,?_,?_⟩
    · rw [same _ le_rfl]
      exact g
    unfold hit
    rw [same _ le_rfl,same _ (Nat.sub_le _ _)]
    exact hv k p ne
  have small : (∑ k∈V.erase j, weight y k) ≤ ((m:ℝ)+1)/2^m := by
    have h : (∑ k∈U, weight r k) ≤ ((m:ℝ)+1)/2^m := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      simpa only [B, Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ,weight] using cost
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=weight r) incl
      (fun k _ _ => weight_nonneg r k))
    refine sum_le_sum fun k v => ?_
    have l := mx k (sub (mem_erase.mp v).2)
    unfold weight r
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l))]
  have one : weight y j ≤ 1/2^m := by
    have l := (e.trans_le u).trans_lt (large K A C Z _ _ z)
    have d : B m ≤ StripWidths.gap j r+1 := by
      have s : B m ≤ W m * B m := Nat.le_mul_of_pos_left _ (by omega)
      exact le_of_not_gt fun v => l.not_ge (Nat.pow_le_pow_left (v.le.trans s) 5)
    unfold weight
    apply one_div_le_one_div_of_le (by positivity)
    unfold fee
    rw [add_comm]
    unfold B r at d
    exact_mod_cast d
  by_cases q : j∈V
  · rw [← sum_erase_add _ _ q]
    apply (add_le_add small one).trans
    rw [← add_div]
    exact le_of_eq (by ring)
  rw [erase_eq_of_notMem q] at small
  exact small.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem partialBound (a : 3≤m) (hj : j∈block (S K A C Z) m y H)
    (mx : ∀ k∈block (S K A C Z) m y H, k≤j) (hc : c∈C j (W m) (m+1)) :
    ∑ k∈block (S K A C Z) m y H, weight y k ≤
      (∑ k∈(block (S K A C Z) m y H).filter
        (fun k => k≠j ∧ ¬hit (Z j (W m) (m+1) c) (W m) (k+1) y), weight y k) +
        ((m:ℝ)+2)/2^m := by
  let miss := fun k => k≠j ∧ ¬hit (Z j (W m) (m+1) c) (W m) (k+1) y
  rw [← sum_filter_add_sum_filter_not (block (S K A C Z) m y H) miss (weight y)]
  apply add_le_add le_rfl
  exact extracted a hj mx hc (filter_subset _ _) fun k hk ne =>
    byContradiction fun h => (mem_filter.mp hk).2 ⟨ne,h⟩

theorem full (a : 3≤m) (hj : j∈block (S K A C Z) m y H)
    (mx : ∀ k∈block (S K A C Z) m y H, k≤j) (hc : c∈C j (W m) (m+1))
    (hv : ∀ k∈block (S K A C Z) m y H, k≠j → hit (Z j (W m) (m+1) c) (W m) (k+1) y) :
    ∑ k∈block (S K A C Z) m y H, weight y k ≤ ((m:ℝ)+2)/2^m :=
  extracted a hj mx hc (Finset.Subset.refl _) hv

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMenuLocal.extracted, #[`ForestMenuEnergy.large, `ForestMenuBlocks.params,
        `ForestMenuWeight.bound, `Nat.mod_mod_of_dvd]),
      (`ForestMenuLocal.partialBound, #[`ForestMenuLocal.extracted]),
      (`ForestMenuLocal.full, #[`ForestMenuLocal.extracted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMenuLocal
