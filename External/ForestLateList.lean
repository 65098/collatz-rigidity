import GuardDualFuture

namespace ForestLateList
open GuardDualFuture Finset

def den (T : ℕ) := A T T
def nums (T : ℕ) := (range (2*T+1)).biUnion fun i =>
  ((range (2*T+1)).filter fun j => A i j ≤ 8*den T ∧ den T ≤ 8*A i j).image (A i)

theorem size (T : ℕ) : (nums T).card≤(2*T+1)*7 := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 7 _).trans
  · rw [card_range,smul_eq_mul]
  intro i _
  apply card_image_le.trans
  let U := (range (2*T+1)).filter fun j => A i j ≤ 8*den T ∧ den T ≤ 8*A i j
  change U.card ≤ 7
  by_cases h : U.Nonempty
  · let m := U.min' h
    have b := (mem_filter.mp (U.min'_mem h)).2.2
    have s : U ⊆ Icc m (m+6) := by
      intro j g
      refine mem_Icc.mpr ⟨U.min'_le j g,?_⟩
      by_contra! v
      have e : 128*A i m ≤ A i j := by
        unfold A
        rw [mul_left_comm,show (128:ℕ)=2^7 by decide,← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have l := (mem_filter.mp g).2.1
      have p : 0<A i m := by unfold A; positivity
      change den T ≤ 8*A i m at b
      omega
    exact (card_le_card s).trans (by rw [Nat.card_Icc];omega)
  simp [not_nonempty_iff_eq_empty.mp h]

theorem mem {a b T : ℕ} (ha : a∈list T) (hb : b∈list T) (l : a≤8*b) (r : b≤8*a) :
    ∃ c∈nums T, a*den T=c*b := by
  obtain ⟨⟨i,u⟩,h,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,t⟩,g,rfl⟩ := mem_image.mp hb
  simp only [mem_product,mem_range] at h g
  let c := A (i+T-j) (u+T-t)
  have e : A i u*den T=c*A j t := by
    unfold c den A
    rw [mul_mul_mul_comm,← pow_add,← pow_add,mul_mul_mul_comm (3^(i+T-j)),
      ← pow_add,← pow_add,Nat.sub_add_cancel (by omega : j ≤ i+T),
      Nat.sub_add_cancel (by omega : t≤u+T)]
  have p : 0<A j t := by unfold A; positivity
  refine ⟨c,mem_biUnion.mpr ⟨i+T-j,mem_range.mpr (by omega),
    mem_image.mpr ⟨u+T-t,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,rfl⟩⟩,e⟩
  · change c ≤ 8*den T
    apply Nat.le_of_mul_le_mul_right _ p
    rw [← e,mul_right_comm]
    exact Nat.mul_le_mul_right _ l
  change den T ≤ 8*c
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_assoc,← e,← mul_assoc,mul_comm (den T)]
  exact Nat.mul_le_mul_right _ r

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateList.size, #[`Finset.card_biUnion_le,`Finset.min'_le,`Nat.card_Icc]),
      (`ForestLateList.mem, #[`GuardDualFuture.list,`ForestLateList.nums,`Nat.sub_add_cancel])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateList
