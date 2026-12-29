import ForestPairs

namespace ForestMonotone
open ForestPairs Classical

theorem bound (h x w W : ℕ) (l : w≤W) (p : x<2^(h+1)) :
    (hits h W x).card ≤ (hits h w x).card * 2^(W-w) := by
  let A := hits h w x ×ˢ Finset.range (2^(W-w))
  rw [show (hits h w x).card * 2^(W-w) = A.card by simp [A]]
  apply Finset.card_le_card_of_injOn (fun r => (r%2^w,r/2^w))
  · intro r hr
    obtain ⟨z,j,a,y,b,e⟩ := Finset.mem_filter.mp hr
    have f := Nat.mod_lt r (Nat.two_pow_pos w)
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr f,j,by omega,y,b,?_⟩,Finset.mem_range.mpr ?_⟩
    · have v : x+2^(h+1)*(r%2^w)<2^(h+1+w) := by
        have t := Nat.mul_le_mul_left (2^(h+1)) f
        rw [Nat.mul_succ,← pow_add] at t
        omega
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (Nat.add_le_add_left l (h+1))),e]
      have t : x+2^(h+1)*r = x+2^(h+1)*(r%2^w)+2^(h+1+w)*(r/2^w) := by
        conv_lhs => rw [← Nat.mod_add_div r (2^w)]
        rw [mul_add,← add_assoc,← mul_assoc,← pow_add]
      rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v]
    · change r/2^w<2^(W-w)
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel l]
      exact Finset.mem_range.mp z
  · intro r _ s _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact (Nat.mod_add_div r (2^w)).symm.trans (by rw [a,b,Nat.mod_add_div])

open Lean in
run_cmd do
  let n := `ForestMonotone.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestPairs.hits, `Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMonotone
