import SkewBudget

namespace PrefixGap
open IslandRestart IslandPortShear

variable {S : Finset ℕ} {H D L m : ℕ} {I J : ℕ → ℕ}

theorem bound
    (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, First D x (I x) ∧ First D (x+1) (J x) ∧
      max (I x) (J x) ≤ H ∧ L ≤ max (I x) (J x)-min (I x) (J x))
    (a : ∀ x∈S, m ≤ min (I x) (J x)) :
    S.card*2^(m+L) ≤ (S.image (fun x => (x%2^m, skew x D (I x) (J x)))).card * 2^H := by
  classical
  let f := fun x => (x%2^m, skew x D (I x) (J x))
  let F := fun x => Finset.range m ∪ Finset.Ico (min (I x) (J x)) (max (I x) (J x))
  rw [← smul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun x hx => Finset.mem_image_of_mem f hx) (fun _ => (2:ℕ)^(m+L))]
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z _
  let T := S.filter fun x => f x = z
  have sub : T ⊆ S := Finset.filter_subset _ _
  have free : ∀ x∈T, F x ⊆ Finset.range H := by
    intro x hx i hi
    have u := a x (sub hx)
    have v := (p x (sub hx)).2.2.1
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hi with q|q
    · have := Finset.mem_range.mp q
      omega
    exact (Finset.mem_Ico.mp q).2.trans_le v
  apply le_trans _ (PathBudget.bound (sub.trans s) free ?_)
  · refine Finset.sum_le_sum fun x hx => Nat.pow_le_pow_right (by decide) ?_
    have u := a x (sub hx)
    have v := (p x (sub hx)).2.2.2
    unfold F
    rw [Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
    · exact Nat.add_le_add_left v _
    refine Finset.disjoint_left.mpr fun i hi gi => ?_
    exact (Finset.mem_range.mp hi).not_ge (u.trans (Finset.mem_Ico.mp gi).1)
  intro x hx i hi y hy eq
  have h : f x = f y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  rcases Finset.mem_union.mp hi with q|q
  · exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (Finset.mem_range.mp q : i+1≤m))
      (show x ≡ y [MOD 2^m] from congrArg Prod.fst h)
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp q
  have X := p x (sub hx)
  have Y := p y (sub hy)
  exact IslandPortSplit.splitBit eq X.1 Y.1 X.2.1 Y.2.1 lo up (congrArg Prod.snd h)

theorem localBound
    (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, First D x (I x) ∧ First D (x+1) (J x) ∧
      max (I x) (J x) ≤ H ∧ L ≤ max (I x) (J x)-min (I x) (J x))
    (a : ∀ x∈S, m ≤ min (I x) (J x))
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (Y : Finset ℝ)
    (v : ∀ x∈S, skew x D (I x) (J x) ∈ Y) :
    S.card*2^(m+L) ≤ Y.card*2^H := by
  apply (bound s p a).trans
  apply Nat.mul_le_mul_right
  apply le_trans _ (Finset.card_image_le (s := Y) (f := Prod.mk r))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨_,v x hx,by rw [c x hx]⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PrefixGap.bound, #[`PathBudget.bound, `IslandPortSplit.splitBit,
        `Finset.card_union_of_disjoint, `Finset.sum_fiberwise_of_maps_to]),
      (`PrefixGap.localBound, #[`PrefixGap.bound, `Finset.card_image_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PrefixGap
