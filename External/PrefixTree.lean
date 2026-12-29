import GuardMatchRows

namespace PrefixTree

private theorem heavy (A : Finset ℕ) (f : ℕ → ℕ) (p : ∀ x, f x < 2) :
    ∃ b : ℕ, A.card ≤ 2*(A.filter fun y => f y = b).card := by
  let B := fun b => A.filter (fun y => f y = b)
  have sub : A ⊆ B 0 ∪ B 1 := by
    intro x hx
    have := p x
    simp [B,hx]
    omega
  have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  by_cases e : (B 0).card ≤ (B 1).card
  · exact ⟨1, show A.card ≤ 2*(B 1).card by omega⟩
  exact ⟨0, show A.card ≤ 2*(B 0).card by omega⟩

theorem branch (S : Finset ℕ) (H : ℕ) (p : S.Nonempty) :
    ∃ x ∈ S, ∀ i ≤ H, S.card ≤ 2^i * (S.filter fun y => y%2^i=x%2^i).card := by
  induction H with
  | zero =>
    obtain ⟨x,hx⟩ := p
    refine ⟨x,hx,fun i hi => ?_⟩
    simp [show i=0 by omega, Nat.mod_one]
  | succ H ih =>
    obtain ⟨x,hx,prev⟩ := ih
    let A := S.filter fun y => y%2^H=x%2^H
    have a : 0 < A.card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    let f := fun y : ℕ => y/2^H%2
    obtain ⟨b,q⟩ := heavy A f (fun y => Nat.mod_lt _ (by decide))
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (A.filter fun y => f y=b).card by omega)
    obtain ⟨za,zb⟩ := Finset.mem_filter.mp hz
    obtain ⟨zs,ze⟩ := Finset.mem_filter.mp za
    refine ⟨z,zs,fun i l => ?_⟩
    rcases eq_or_lt_of_le l with rfl|u
    · have sub : (A.filter fun y => f y=b) ⊆
          S.filter fun y => y%2^(H+1)=z%2^(H+1) := by
        intro y hy
        obtain ⟨ya,yb⟩ := Finset.mem_filter.mp hy
        obtain ⟨ys,ye⟩ := Finset.mem_filter.mp ya
        refine Finset.mem_filter.mpr ⟨ys,?_⟩
        unfold f at yb zb
        rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=z),ye,ze,yb,zb]
      apply (prev H le_rfl).trans
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub)))
    · have d := Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ u)
      have e : z%2^i=x%2^i := by
        rw [← Nat.mod_mod_of_dvd z d,ze,Nat.mod_mod_of_dvd x d]
      rw [e]
      exact prev i (Nat.le_of_lt_succ u)

open Lean in
run_cmd do
  for (n,deps) in #[
      (``heavy, #[`Finset.card_union_le]),
      (`PrefixTree.branch, #[``heavy, `Nat.mod_mul, `Nat.mod_mod_of_dvd])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PrefixTree
