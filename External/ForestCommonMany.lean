import ForestCommonStep

namespace ForestCommonMany
open Finset

theorem many (V Y : Finset ℕ) (T : ℕ → Finset ℕ) (N t m : ℕ)
    (pos : 0<V.card) (a : m*2≤N) (b : 0<N) (u : Y.card≤2^t*N)
    (p : ∀ v∈V,T v⊆Y ∧ N≤(T v).card) :
    ∃ E⊆Y,E.card=m ∧ ∃ W⊆V,V.card≤W.card*2^(m*(t+1)) ∧ ∀ v∈W,E⊆T v := by
  induction m with
  | zero =>
    exact ⟨∅,empty_subset _,card_empty,V,Subset.rfl,by simp,fun _ _ => empty_subset _⟩
  | succ m ih =>
    obtain ⟨E,s,e,W,h,w,d⟩ := ih (by omega)
    have z : 0<W.card := by
      by_contra! q
      rw [Nat.eq_zero_of_le_zero q,zero_mul] at w
      omega
    obtain ⟨y,r,l,k⟩ := ForestCommonStep.step W Y E T N t z (by omega) b u
      (fun v q => p v (h q))
    refine ⟨insert y E,insert_subset r s,by rw [card_insert_of_notMem l,e],
      W.filter (fun v => y∈T v),(filter_subset _ _).trans h,?_,?_⟩
    · apply w.trans
      rw [Nat.succ_mul,add_comm (m*(t+1)),pow_add,← mul_assoc]
      exact Nat.mul_le_mul_right _ k
    intro v f
    exact insert_subset (mem_filter.mp f).2 (d v (mem_filter.mp f).1)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCommonMany.many, #[`ForestCommonStep.step,`Finset.card_insert_of_notMem,
        `Nat.mul_le_mul_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCommonMany
