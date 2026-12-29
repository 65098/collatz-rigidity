import GuardLinkCluster

namespace ForestPoolPack
open Finset

theorem pack {α : Type} (A : α → Finset ℕ) (P : α → Prop) (R : ℕ → ℕ → Prop)
    (sym : ∀ x y, R x y → R y x) (m b cap : ℕ) (cost : m*b≤cap)
    (pick : ∀ U : Finset ℕ, U.card≤cap → ∃ x, P x ∧ (A x).card≤b ∧
      ∀ y∈U, ∀ z∈A x, R y z) :
    ∃ f : ℕ → α, (∀ i<m, P (f i)) ∧ ∀ i<m, ∀ j<m, i≠j →
      ∀ y∈A (f i), ∀ z∈A (f j), R y z := by
  suffices h : ∃ f : ℕ → α, (∀ i<m, P (f i) ∧ (A (f i)).card≤b) ∧
      ∀ i<m, ∀ j<m, i≠j → ∀ y∈A (f i), ∀ z∈A (f j), R y z by
    obtain ⟨f,p,d⟩ := h
    exact ⟨f,fun i u => (p i u).1,d⟩
  induction m with
  | zero =>
    obtain ⟨x,_⟩ := pick ∅ (by simp)
    exact ⟨fun _ => x,by simp⟩
  | succ m ih =>
    have c := (Nat.mul_le_mul_right b (Nat.le_succ m)).trans cost
    obtain ⟨f,p,d⟩ := ih c
    let U := (range m).biUnion fun i => A (f i)
    have size : U.card≤cap := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ b (fun i t => (p i (mem_range.mp t)).2)).trans
      rwa [smul_eq_mul,card_range]
    obtain ⟨x,h,u,q⟩ := pick U size
    have sub (i : ℕ) (v : i<m) : A (f i) ⊆ U :=
      fun _ a => mem_biUnion.mpr ⟨i,mem_range.mpr v,a⟩
    refine ⟨fun i => if i=m then x else f i,?_,?_⟩
    · intro i v
      by_cases e : i=m
      · simp only [if_pos e]; exact ⟨h,u⟩
      simp only [if_neg e]; exact p i (by omega)
    intro i v j w ne
    by_cases a : i=m <;> by_cases l : j=m
    · omega
    · simp only [if_pos a,if_neg l]
      exact fun y s z t => sym z y (q z (sub j (by omega) t) y s)
    · simp only [if_neg a,if_pos l]
      exact fun y s => q y (sub i (by omega) s)
    simp only [if_neg a,if_neg l]
    exact d i (by omega) j (by omega) ne

open Lean in
run_cmd do
  let n := `ForestPoolPack.pack
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_biUnion_le, `Finset.sum_le_card_nsmul] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestPoolPack
