import PrefixTree

namespace PrefixMass
open Classical
noncomputable section

def Rich (S : Finset ℕ) (H x : ℕ) : Prop :=
  ∀ i≤H, S.card ≤ 2*2^i*(S.filter fun y => y%2^i=x%2^i).card

private def Bad (S : Finset ℕ) (H i x : ℕ) : Prop :=
  ∃ j, i≤j ∧ j≤H ∧ 2*2^j*(S.filter fun y => y%2^j=x%2^j).card < S.card

private def losers (S : Finset ℕ) (H i r : ℕ) :=
  S.filter fun x => x%2^i=r ∧ Bad S H i x

private theorem bound (S : Finset ℕ) (H i r : ℕ) (l : i≤H) :
    2*2^i*(losers S H i r).card ≤ S.card := by
  induction l using Nat.decreasingInduction generalizing r with
  | self =>
    by_cases e : (losers S H H r).Nonempty
    · obtain ⟨x,t⟩ := e
      obtain ⟨_,a,j,b,c,d⟩ := Finset.mem_filter.mp t
      have eq := le_antisymm c b
      subst j
      apply le_trans _ d.le
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro y u
      obtain ⟨v,w,_⟩ := Finset.mem_filter.mp u
      exact Finset.mem_filter.mpr ⟨v,w.trans a.symm⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp e]
  | of_succ i l ih =>
    by_cases e : 2*2^i*(S.filter fun x => x%2^i=r).card ≤ S.card
    · exact le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card (by
        intro x u
        obtain ⟨v,w,_⟩ := Finset.mem_filter.mp u
        exact Finset.mem_filter.mpr ⟨v,w⟩))) e
    have sub : losers S H i r ⊆ losers S H (i+1) r ∪ losers S H (i+1) (r+2^i) := by
      intro x u
      obtain ⟨v,w,j,a,b,c⟩ := Finset.mem_filter.mp u
      have ne : i≠j := by
        intro t
        subst j
        rw [w] at c
        exact e c.le
      have f : Bad S H (i+1) x := ⟨j,by omega,b,c⟩
      have y : x/2^i%2<2 := Nat.mod_lt _ (by decide)
      apply Finset.mem_union.mpr
      rcases (show x/2^i%2=0 ∨ x/2^i%2=1 by omega) with t|t
      · left
        exact Finset.mem_filter.mpr ⟨v,by rw [pow_succ,Nat.mod_mul,w,t];simp,f⟩
      right
      exact Finset.mem_filter.mpr ⟨v,by rw [pow_succ,Nat.mod_mul,w,t];simp,f⟩
    have d := Nat.mul_le_mul_left (2*2^i)
      ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    have a := ih r
    have b := ih (r+2^i)
    rw [pow_succ] at a b
    linarith only [d,a,b]

theorem unrestricted (S : Finset ℕ) (H : ℕ) :
    S.card ≤ 2*(S.filter (Rich S H)).card := by
  have b := bound S H 0 0 (by omega)
  have sub : S ⊆ S.filter (Rich S H) ∪ losers S H 0 0 := by
    intro x u
    apply Finset.mem_union.mpr
    by_cases w : Rich S H x
    · exact .inl (Finset.mem_filter.mpr ⟨u,w⟩)
    unfold Rich at w
    push Not at w
    obtain ⟨i,l,e⟩ := w
    exact .inr (Finset.mem_filter.mpr ⟨u,by simp [Nat.mod_one],i,by omega,l,e⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem many (S : Finset ℕ) (H : ℕ) (p : S⊆Finset.range (2^H)) :
    S.card ≤ 2*(S.filter (Rich S H)).card := by
  have _ := p
  exact unrestricted S H

open Lean in
run_cmd do
  for (n,deps) in #[
      (``bound, #[`Nat.mod_mul, `Finset.card_union_le]),
      (`PrefixMass.unrestricted, #[``bound, `Finset.card_union_le]),
      (`PrefixMass.many, #[`PrefixMass.unrestricted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end PrefixMass
