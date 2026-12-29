import IslandNine

namespace EightResidue
open PrimitiveRoots IslandNine IslandRules AdjacentSmall

noncomputable def hits (h : Nat) :=
  tally (fun t => 2^(h+8) ≤ t ∧ t%256 = 29 ∧ Clean t) (2^(h+9))

noncomputable def pairs (h : Nat) :=
  tally (fun k => 2^h ≤ k ∧ diff (162*k+19)) (2^(h+1))

theorem equal (h : Nat) : hits h = pairs h := by
  unfold hits pairs
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, show 2^8=256 by decide,
    show 2^9=512 by decide, Nat.pow_one]
  apply Nat.le_antisymm
  · apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul _))
    apply sumCover _ _ (fun k t => t = x k)
    · rintro t l ⟨a,r,c⟩
      have e : t = x (t/256) := by unfold x; omega
      rw [e] at c
      exact ⟨t/256, by omega, ⟨by omega,(equiv _).mp c⟩,e⟩
    · intro k _ _
      apply FloorUnion.cover _ (fun _ t => t = x k)
      · exact fun _ _ e => ⟨0, by decide,e⟩
      · intro _ _ _ _ _ _ u v
        exact u.trans v.symm
  · apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul _))
    apply sumCover _ _ (fun t k => t = x k)
    · rintro k l ⟨a,d⟩
      exact ⟨x k, by unfold x; omega,
        ⟨by unfold x; omega, by unfold x; omega,(equiv k).mpr d⟩,rfl⟩
    · intro t _ _
      apply FloorUnion.cover _ (fun _ k => t = x k)
      · exact fun _ _ e => ⟨0, by decide,e⟩
      · intro _ _ _ _ _ _ u v
        unfold x at u v
        omega

end EightResidue
