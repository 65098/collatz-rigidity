import StripLate
namespace RightLate
open StripInterval StripSlab StripScale StripJoint GateTest Clock24 CrossScale Filter Classical StripLate

theorem diagonal (all : ∀ x, 0<x → Converges x) {h i g r x X t : ℕ}
    (f : Frame h i g r x X) (w : t∈good (size h g) i x X) :
    ∃ m k, Outside h i (size h g) m k ∧
      run (x+2^i*t) m = 1 ∧ run (X+2^i*t) k=1 := by
  have b := Finset.mem_range.mp (Finset.mem_sdiff.mp w).1
  have p := (Nat.two_pow_pos h).trans_le (f.2.2.1 t b).1
  obtain ⟨a,c⟩ : 0<x+2^i*t ∧ 0<X+2^i*t := by rcases f.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨m,u⟩ := all _ a
  obtain ⟨k,v⟩ := all _ c
  exact ⟨m,k,outside f w b (u.trans v.symm),u,v⟩

theorem exactCross :
    (∀ᶠ h in atTop, ∀ i g r x X T, Frame h i g r x X → Large h i g x X T →
      ∃ t∈T, ∃ u∈T, ∃ m k, Outside h i (size h g) m k ∧
        run (x+2^i*t) m = run (X+2^i*u) k) ↔
    ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,fun all => Eventually.of_forall ?_⟩
  intro h i g r x X T f large
  have e : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! z
    have a := large.2
    rw [Nat.eq_zero_of_le_zero z, mul_zero] at a
    exact Nat.not_lt_zero _ a
  obtain ⟨t,w⟩ := e
  obtain ⟨m,k,o,u,v⟩ := diagonal all f (large.1 w)
  exact ⟨t,w,t,w,m,k,o,u.trans v.symm⟩
#print axioms diagonal
#print axioms exactCross
end RightLate
