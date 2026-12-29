import LockBudget

namespace PathBudget

def weight (F : ℕ → Finset ℕ) (i x : ℕ) : ℕ :=
  2^((F x).filter (fun j => i ≤ j)).card

theorem step (F : ℕ → Finset ℕ) (i x : ℕ) :
    weight F i x ≤ 2*weight F (i+1) x := by
  have sub : (F x).filter (fun j => i ≤ j) ⊆ insert i ((F x).filter (fun j => i+1 ≤ j)) := by
    intro j m
    obtain ⟨u,v⟩ := Finset.mem_filter.mp m
    rcases eq_or_lt_of_le v with e|l
    · exact Finset.mem_insert.mpr (.inl e.symm)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨u,l⟩))
  unfold weight
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide)
    ((Finset.card_le_card sub).trans (Finset.card_insert_le _ _))

/-- Restrict to one residue class at depth i and charge only later bits. -/
theorem subtree {S : Finset ℕ} {H : ℕ} {F : ℕ → Finset ℕ}
    (s : S ⊆ Finset.range (2^H)) (f : ∀ x ∈ S, F x ⊆ Finset.range H)
    (w : ∀ x ∈ S, ∀ i ∈ F x, ∀ y ∈ S, x%2^i = y%2^i → x%2^(i+1) = y%2^(i+1))
    {i : ℕ} (l : i ≤ H) :
    ∀ A ⊆ S, (∀ x ∈ A, ∀ y ∈ A, x%2^i = y%2^i) →
      (∑ x ∈ A, weight F i x) ≤ 2^(H-i) := by
  induction l using Nat.decreasingInduction with
  | self =>
    intro A sub eq
    have small : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x a y b
      simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp (s (sub a))),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (s (sub b)))] using eq x a y b
    have e (x) (a : x ∈ A) : weight F H x ≤ 1 := by
      have z : (F x).filter (fun j => H ≤ j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j m
        obtain ⟨u,v⟩ := Finset.mem_filter.mp m
        exact (Finset.mem_range.mp (f x (sub a) u)).not_ge v
      simp [weight,z]
    simpa using (Finset.sum_le_card_nsmul A _ 1 e).trans
      (show A.card • (1:ℕ) ≤ 2^(H-H) by simpa using small)
  | of_succ i l ih =>
    intro A sub eq
    rw [show H-i = H-(i+1)+1 by omega, pow_succ']
    by_cases u : LockBudget.Locks A i (i+1)
    · apply le_trans _ (Nat.mul_le_mul_left 2 (ih A sub
        (fun x a y b => u x a y b (eq x a y b))))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => step F i x)
    have free (x) (a : x ∈ A) : i ∉ F x := by
      intro m
      have q (y) (b : y ∈ A) := w x (sub a) i m y (sub b) (eq x a y b)
      exact u (fun y b z c _ => (q y b).symm.trans (q z c))
    have e : (∑ x ∈ A, weight F i x) = ∑ x ∈ A, weight F (i+1) x := by
      apply Finset.sum_congr rfl
      intro x a
      have v : (F x).filter (fun j => i ≤ j) = (F x).filter (fun j => i+1 ≤ j) := by
        apply Finset.filter_congr
        intro j m
        have ne : i ≠ j := fun r => free x a (r.symm ▸ m)
        omega
      unfold weight
      rw [v]
    let P := fun x : ℕ => x/2^i%2 = 0
    have child (x) (a : x ∈ A) (y) (b : y ∈ A) (v : P x ↔ P y) :
        x%2^(i+1) = y%2^(i+1) := by
      unfold P at v
      have t : x/2^i%2 = y/2^i%2 := by omega
      rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=y),eq x a y b,t]
    rw [e, ← Finset.sum_filter_add_sum_filter_not A P, two_mul]
    apply Nat.add_le_add
    · apply ih _ (Finset.Subset.trans (Finset.filter_subset _ _) sub)
      intro x a y b
      obtain ⟨xa,p⟩ := Finset.mem_filter.mp a
      obtain ⟨yb,q⟩ := Finset.mem_filter.mp b
      exact child x xa y yb (iff_of_true p q)
    · apply ih _ (Finset.Subset.trans (Finset.filter_subset _ _) sub)
      intro x a y b
      obtain ⟨xa,p⟩ := Finset.mem_filter.mp a
      obtain ⟨yb,q⟩ := Finset.mem_filter.mp b
      exact child x xa y yb (iff_of_false p q)

theorem bound {S : Finset ℕ} {H : ℕ} {F : ℕ → Finset ℕ}
    (s : S ⊆ Finset.range (2^H)) (f : ∀ x ∈ S, F x ⊆ Finset.range H)
    (w : ∀ x ∈ S, ∀ i ∈ F x, ∀ y ∈ S, x%2^i = y%2^i → x%2^(i+1) = y%2^(i+1)) :
    (∑ x ∈ S, 2^(F x).card) ≤ 2^H := by
  simpa [weight] using subtree s f w (Nat.zero_le H) S (Finset.Subset.refl S)
    (by intros; simp [Nat.mod_one])

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PathBudget.step, #[`Finset.card_insert_le]),
      (`PathBudget.subtree, #[`PathBudget.step, `LockBudget.Locks, `Finset.sum_filter_add_sum_filter_not]),
      (`PathBudget.bound, #[`PathBudget.subtree])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PathBudget
