import StripLate

namespace TreeCut
open StripInterval StripScale

/-- A dense set of lift parameters retains enough mass after the deviation cut.
The argument works uniformly in the geometry of the frame. -/
theorem retain {h i g r x X : ℕ} (hp : 6144≤h.log2) (_q : Frame h i g r x X)
    (M : Finset ℕ) (u : M⊆Finset.range (2^(size h g)))
    (v : 2^(size h g)<2*(h+1)^2*M.card) :
    ∃ T ⊆ M, StripLate.Large h i g x X T := by
  let n := size h g
  let R := good n i x X
  let T := M ∩ R
  refine ⟨T,Finset.inter_subset_left,Finset.inter_subset_right,?_⟩
  have scale : 32*(h+1)^2≤(n+1)^6 := by
    have y : h+1≤2^(h.log2+1) := Nat.lt_log2_self (n:=h)
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left y 2)).trans
    apply le_trans _ (Nat.pow_le_pow_left (show 2^(3*h.log2/8)≤n+1 by
      unfold n size base;omega) 6)
    change 2^5*(2^(h.log2+1))^2 ≤ (2^(3*h.log2/8))^6
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have mass : M.card+R.card≤2^n+T.card := by
    rw [← Finset.card_union_add_card_inter]
    exact Nat.add_le_add_right ((Finset.card_le_card
      (Finset.union_subset u (show R ⊆ Finset.range (2^n) from Finset.sdiff_subset))).trans_eq
      (Finset.card_range _)) _
  have m : (M.card:ℝ)+R.card≤2^n+(T.card:ℝ) := by exact_mod_cast mass
  have l : (2:ℝ)^n<2*((h:ℝ)+1)^2*(M.card:ℝ) := by exact_mod_cast v
  have s : (32:ℝ)*((h:ℝ)+1)^2 ≤ ((n:ℝ)+1)^6 := by exact_mod_cast scale
  have er : 4/((n:ℝ)+1)^6 ≤ 1/(8*((h:ℝ)+1)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [s]
  have t := (le_div_iff₀ (by positivity)).mp
    ((sub_le_sub_left er (1:ℝ)).trans (weight n i x X))
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,sub_le_comm,le_div_iff₀ (by positivity)] at t
  change ((2:ℝ)^n-R.card)*(8*((h:ℝ)+1)^2)≤2^n at t
  have k := mul_le_mul_of_nonneg_left m (by positivity : 0≤8*((h:ℝ)+1)^2)
  have f : (2:ℝ)^n<8*((h:ℝ)+1)^2*(T.card:ℝ) := by
    linarith only [t,l,k,show (0:ℝ)<2^n by positivity]
  exact_mod_cast f

open Lean in
run_cmd do
  let n := `TreeCut.retain
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`StripInterval.weight, `Finset.card_union_add_card_inter] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end TreeCut
