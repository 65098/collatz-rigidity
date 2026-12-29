import ForestDelay

namespace ForestSix
open GuardSourceTower Finset Classical
noncomputable section

def slow (j : ℕ) := (DepthPool.pool j).filter fun y => (StripWidths.gap j y+1)^5 ≤ j

private theorem row {j H : ℕ} (l : j<H) :
    mass slow j ≤ ∑ k∈range H, if (2^(5*k))^2 ≤ j then
      mass (StripVolume.low (2^(2*k+2))) j else 0 := by
  let A := (range H).filter fun k => (2^(5*k))^2 ≤ j
  have sub : slow j ⊆ A.biUnion (fun k => StripVolume.low (2^(2*k+2)) j) := by
    intro y b
    obtain ⟨p,u⟩ := mem_filter.mp b
    let g := StripWidths.gap j y
    let k := (g+1).log2/2
    have a : 2^(2*k) ≤ g+1 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show 2*k ≤ (g+1).log2 by unfold k; omega)).trans (Nat.log2_self_le (by omega))
    have t : g+1 < 2^(2*k+2) := (Nat.lt_log2_self (n:=g+1)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold k; omega))
    have z : (2^(5*k))^2 ≤ j := by
      rw [← pow_mul]
      rw [show 5*k*2=2*k*5 by ring, pow_mul]
      exact (Nat.pow_le_pow_left a 5).trans u
    have v : 2^k ≤ (2^(5*k))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have e : k∈range H := mem_range.mpr (by have := Nat.lt_two_pow_self (n:=k); omega)
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨e,z⟩,
      mem_filter.mpr ⟨p,Nat.le_of_succ_le t.le⟩⟩
  rw [← sum_filter]
  unfold mass
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) (by positivity)

private theorem block {C b : ℝ} (p : 0≤C) (k : ℕ)
    (a : ((2^(5*k):ℕ):ℝ)*b ≤ C*((↑(2^(2*k+2):ℕ):ℝ)+1)^2) :
    b ≤ 25*C*(1/2:ℝ)^k := by
  push_cast at a
  rw [pow_add, mul_comm 2 k, mul_comm 5 k, pow_mul, pow_mul] at a
  have z : ((2:ℝ)^k)^2*2^2+1 ≤ 5*(2^k)^2 := by
    linarith [one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)) (n:=2)]
  have q := a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z 2) p)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<((2:ℝ)^k)^5)
  rw [div_pow, one_pow]
  exact q.trans (le_of_eq (by field_simp; ring))

theorem paid : Summable (mass slow) := by
  obtain ⟨C,p,cap⟩ := ForestDelay.bound
  have s := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_left (25*C)
  apply summable_of_sum_range_le (c:=∑' k : ℕ, 25*C*(1/2:ℝ)^k)
    (fun j => by unfold mass; positivity)
  intro H
  apply (sum_le_sum (s:=range H) fun j l => row (mem_range.mp l)).trans
  rw [sum_comm]
  apply le_trans _ (s.sum_le_tsum (range H) (fun _ _ => by positivity))
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter]
  exact block p k (cap (2^(2*k+2)) (2^(5*k)) H (by change 0 < 2^(5*k); positivity))

open Lean in
run_cmd do
  for (n,deps) in #[
      (``row, #[`Finset.card_biUnion_le, `Nat.log2_self_le]),
      (`ForestSix.paid, #[``row, ``block, `ForestDelay.bound, `Finset.sum_comm,
        `summable_geometric_of_lt_one])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end ForestSix
