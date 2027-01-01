import MutualFamily
namespace SelectionIntent
open PairRetention PairDelay PrimitiveRoots WordCover OddCharge TripleAverage Classical

theorem distinct (N A R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (col : ∀ v<N, A*tally (fun i => bad i v) N ≤ R)
    (m : Nat) (mass : m*(2*R)<A*tally P N)
    (diag : ∀ x<N, P x → bad x x) :
    ∃ f : Nat → Nat, (∀ i<m, f i<N ∧ P (f i)) ∧
      ∀ i<m, ∀ j<m, i≠j → f i ≠ f j ∧ ¬bad (f i) (f j) := by
  obtain ⟨f,l,b⟩ := MutualFamily.select N A R P bad col m mass
  refine ⟨f,l,?_⟩
  intro i hi j hj ne
  have q := b i hi j hj ne
  refine ⟨?_,q⟩
  intro e
  rw [e] at q
  exact q (diag _ (l j hj).1 (l j hj).2)

theorem singleton :
    (∀ v<1, 1*tally (fun _ : Nat => False) 1 ≤ 0) ∧
    2*(2*0)<1*tally (fun x => x=0) 1 ∧
    ¬∃ f : Nat → Nat, (∀ i<2, f i<1) ∧ f 0 ≠ f 1 := by
  refine ⟨fun _ _ => ?_,?_,?_⟩
  · simp [tally,bit,Competition.empty]
  · simp [tally,bit,bill]
  · rintro ⟨f,h,k⟩
    have := h 0 (by decide)
    have := h 1 (by decide)
    omega
#print axioms distinct
#print axioms singleton
end SelectionIntent
