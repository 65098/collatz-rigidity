import ForestCoreMatrix
import GuardDualStrip

namespace ForestCoreGrid
open GuardDualTable GuardDualSync GuardDualLine GuardDualStrip ForestDualGate ForestCoreMatrix
open GateTest Finset Classical Filter
variable {n : ℕ}

theorem trim {S : Finset ℕ} {D : ℕ → Data n} (g : Matrix S D) :
    ∃ U⊆S, Grid U D ∧ S.card≤U.card*2^extraFee n := by
  let V := fun c => S.filter (fun i => record (D i)=c)
  letI : Nonempty (Fin (M n)) := ⟨⟨0,by unfold M;omega⟩⟩
  letI : Nonempty (Fin (bound n)) := ⟨⟨0,by unfold bound M;positivity⟩⟩
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u {i} (v : i∈V c) := (mem_filter.mp v).1
  refine ⟨V c,filter_subset _ _,⟨⟨fun i v => g.1 i (u v),fun i v k w => g.2.1 i (u v) k (u w),
    fun i v k w => g.2.2 i (u v) k (u w)⟩,fun i v k w => GuardDualStrip.decode
    (g.1 _ (u v)) (g.1 _ (u w)) ((mem_filter.mp v).2.trans (mem_filter.mp w).2.symm)⟩,?_⟩
  have sub : S ⊆ univ.biUnion V := fun i v => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rw [card_univ,smul_eq_mul,mul_comm] at z
  exact z.trans (Nat.mul_le_mul_left _ (price n))
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Grid S D ∧ (∀ i∈S, Deep (D i)) ∧
      2^bits n < (S.card+1)*2^(extraFee n+fee n) := by
  apply (ForestCoreMatrix.forced bad).mono
  rintro n ⟨S,D,h,d,v⟩
  obtain ⟨U,b,g,t⟩ := trim h
  refine ⟨U,D,g,fun i a => d i (b a),v.trans_le ?_⟩
  rw [pow_add,← mul_assoc,add_mul U.card,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add t (Nat.two_pow_pos _))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreGrid.trim, #[`GuardDualStrip.decode, `GuardDualStrip.price, `Finset.filter_subset]),
      (`ForestCoreGrid.forced, #[`ForestCoreGrid.trim, `ForestCoreMatrix.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreGrid
