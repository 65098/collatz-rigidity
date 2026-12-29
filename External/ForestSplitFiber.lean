import ForestOddEarlyJoint

namespace ForestSplitFiber
open CrossScale Clock24 Finset

theorem upper (x t : ℕ) :
    OddCharge.top x t+2^t ≤ 3^odds x t*(x+2^(t-odds x t)) := by
  induction t with
  | zero => simp [OddCharge.top,run,odds]
  | succ t ih =>
    rcases OddCharge.update x t with ⟨h,u,_⟩|⟨h,u,_⟩
    · have l := ForestGateFiber.oddCount x t
      have b : 2^t ≤ 3^odds x t*2^(t-odds x t) := by
        apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (odds x t)))
        rw [←pow_add,Nat.add_sub_of_le l]
      rw [u,odds,h,add_zero,show t+1-odds x t=t-odds x t+1 by omega,pow_succ 2 t,pow_succ 2 (t-odds x t)]
      linarith only [ih,b]
    rw [u,odds,h,Nat.add_sub_add_right,pow_succ 2 t,pow_succ 3]
    linarith only [ih]

theorem close {x y t m : ℕ} (e : run x t=run y t) (p : odds x t=m) (q : odds y t=m) :
    y<x+2^(t-m) := by
  have L := upper x t
  have R := OddCharge.ordered y t
  unfold OddCharge.top at L R
  unfold OddCharge.base at R
  rw [e,p] at L
  rw [q] at R
  apply Nat.lt_of_mul_lt_mul_left (a:=3^m)
  exact R.trans_lt ((Nat.lt_add_of_pos_right (Nat.two_pow_pos t)).trans_le L)

theorem card {A : Finset ℕ} {t m : ℕ} (h : ∀ x∈A,odds x t=m) :
    A.card≤(A.image fun x=>run x t).card*2^(t-m) := by
  let Y := A.image fun x => run x t
  let S := fun z => A.filter fun x => run x t=z
  have small (z) (Z : z∈Y) : (S z).card≤2^(t-m) := by
    obtain ⟨i,I,e⟩ := mem_image.mp Z
    obtain ⟨x,X,l⟩ := exists_min_image (S z) id ⟨i,mem_filter.mpr ⟨I,e⟩⟩
    have sub : S z ⊆ Ico x (x+2^(t-m)) := by
      intro y J
      obtain ⟨u,p⟩ := mem_filter.mp X
      obtain ⟨v,q⟩ := mem_filter.mp J
      exact mem_Ico.mpr ⟨l y J,close (p.trans q.symm) (h x u) (h y v)⟩
    exact (card_le_card sub).trans (by simp)
  have sub : A⊆Y.biUnion S := by
    intro x X
    exact mem_biUnion.mpr ⟨run x t,mem_image_of_mem _ X,mem_filter.mpr ⟨X,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ small).trans (by rw [smul_eq_mul])))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSplitFiber.upper, #[`OddCharge.update,`ForestGateFiber.oddCount]),
      (`ForestSplitFiber.close, #[`ForestSplitFiber.upper,`OddCharge.ordered]),
      (`ForestSplitFiber.card, #[`ForestSplitFiber.close,`Finset.exists_min_image,`Finset.card_biUnion_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSplitFiber
