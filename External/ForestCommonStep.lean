import GuardLinkCluster

namespace ForestCommonStep
open Finset

theorem step (V Y E : Finset ℕ) (T : ℕ → Finset ℕ) (N t : ℕ)
    (pos : 0<V.card) (a : E.card*2≤N) (b : 0<N) (u : Y.card≤2^t*N)
    (p : ∀ v∈V, T v⊆Y ∧ N≤(T v).card) :
    ∃ y∈Y, y∉E ∧ V.card≤(V.filter fun v => y∈T v).card*2^(t+1) := by
  let Z := Y \ E
  let W := fun y => V.filter fun v => y∈T v
  have area (v) (h : v∈V) : N≤(T v \ E).card*2 := by
    have := card_le_card_sdiff_add_card (s:=T v) (t:=E)
    have := (p v h).2
    omega
  have support (v) (h : v∈V) : T v \ E = Z.filter fun y => y∈T v := by
    ext y
    simp only [Z,mem_sdiff,mem_filter]
    exact ⟨fun ⟨r,s⟩ => ⟨⟨(p v h).1 r,s⟩,r⟩,fun ⟨⟨_,s⟩,r⟩ => ⟨r,s⟩⟩
  have nz : Z.Nonempty := by
    obtain ⟨v,h⟩ := card_pos.mp pos
    have := area v h
    rw [support v h] at this
    have := card_filter_le Z (fun y => y∈T v)
    exact card_pos.mp (by omega)
  obtain ⟨y,m,top⟩ := exists_max_image Z (fun z => (W z).card) nz
  refine ⟨y,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,?_⟩
  apply Nat.le_of_mul_le_mul_right _ b
  calc
    V.card*N ≤ ∑ v∈V, (T v \ E).card*2 := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum area
    _ = (∑ z∈Z, (W z).card)*2 := by
      rw [← sum_mul]
      simp_rw [W,card_filter]
      rw [sum_comm]
      exact congrArg (· * 2) (sum_congr rfl fun v h =>
        (congrArg card (support v h)).trans (card_filter ..))
    _ ≤ Z.card*(W y).card*2 := by
      rw [← smul_eq_mul Z.card]
      exact Nat.mul_le_mul_right _ (sum_le_card_nsmul _ _ _ top)
    _ ≤ (2^t*N)*(W y).card*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((card_le_card (show Z⊆Y from sdiff_subset)).trans u))
    _ = _ := by unfold W;rw [pow_succ];ring

open Lean in
run_cmd do
  let n := `ForestCommonStep.step
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_le_card_sdiff_add_card, `Finset.exists_max_image, `Finset.sum_comm] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestCommonStep
