namespace EventualBudget

/-- An arbitrary finite increasing list above a given floor, with a common
threshold for all its eventual properties. -/
theorem increasing {F : Nat → Nat → Prop}
    (h : ∀ H, ∃ z > H, ∃ L, ∀ d ≥ L, F z d) (n H : Nat) :
    ∃ (z : Nat → Nat) (L : Nat), (∀ i < n, H < z i) ∧
      (∀ i j, i < j → j < n → z i < z j) ∧
      ∀ d ≥ L, ∀ i < n, F (z i) d := by
  induction n generalizing H with
  | zero => exact ⟨fun _ => 0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, K, p⟩ := h H
    obtain ⟨z, L, b, s, q⟩ := ih x
    refine ⟨fun i => Nat.casesOn i x z, max K L, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hx
      | succ i => exact Nat.lt_trans hx (b i (by omega))
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact b j (by omega)
        | succ i => exact s i j (by omega) (by omega)
    · intro d hd i hi
      cases i with
      | zero => exact p d (by omega)
      | succ i => exact q d (by omega) i (by omega)

/-- The common threshold can depend on the number of distinct witnesses. -/
theorem simultaneous {F : Nat → Nat → Prop}
    (h : ∀ H, ∃ z > H, ∃ L, ∀ d ≥ L, F z d) (n : Nat) :
    ∃ (z : Nat → Nat) (L : Nat),
      (∀ i < n, ∀ j < n, i ≠ j → z i ≠ z j) ∧
      ∀ d ≥ L, ∀ i < n, F (z i) d := by
  obtain ⟨z, L, _, s, q⟩ := increasing h n 0
  refine ⟨z, L, ?_, q⟩
  intro i hi j hj ne
  by_cases lt : i < j
  · exact Nat.ne_of_lt (s i j lt hj)
  · exact Ne.symm (Nat.ne_of_lt (s j i (by omega) hi))

end EventualBudget
