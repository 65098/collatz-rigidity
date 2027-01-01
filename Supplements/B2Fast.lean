import GuardFastLength
namespace B2Fast
open GateTest Finset IslandPortThin Classical Filter

theorem late_identity_iff (K : ℕ → ℕ → ℕ → ℕ) :
    (∃ R, 0 ≤ R ∧ ForestFast.late K id R) ↔ ∀ x, 0 < x → Converges x := by
  constructor
  · rintro ⟨R,r,v⟩
    apply CollatzGoal.criterion.mpr
    exact GuardFastLength.fifth K monotone_id r v 0
      (Frequently.of_forall (fun _ _ _ _ => by simp))
  intro g
  refine ⟨0, le_rfl, ?_⟩
  intro i x H h
  have d := (mem_sdiff.mp (mem_filter.mp h).1).1
  have u := (mem_filter.mp (mem_filter.mp (mem_filter.mp d).1).1).2
  exact (u.1.1.2.2 (g _ (Nat.succ_pos _))).elim
#print axioms late_identity_iff
end B2Fast
