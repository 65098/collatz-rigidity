import Proofs.GuardSparse

namespace GuardPacking
open GuardSwitch GuardSparse PrimitiveRoots WordCover OddCharge Classical CrossScale

def Passed (d x : Nat) := x%3≠0 ∧ Check x d

theorem disjoint {d x y i j : Nat} (a : Passed d x) (b : Passed d y)
    (ne : x≠y) (p : i≤d) (q : j≤d) : run x i≠run y j := by
  intro e
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · exact b.2 x l a.1 i p j q e
  · exact a.2 y l b.1 j q i p e.symm

/-- The chosen clocks may depend on the source, and need not be consecutive.
Only their values must be distinct within the half-open interval [A,A+W). -/
def Visits (d k A W x : Nat) :=
  ∃ t : Nat → Nat, (∀ i≤k, t i≤d ∧ A≤run x (t i) ∧ run x (t i)<A+W) ∧
    ∀ i≤k, ∀ j≤k, run x (t i)=run x (t j) → i=j

private theorem flat (n : Nat) : tally (fun _ => True) n=n := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih => rw [bill,ih];simp [bit]

theorem pack (P : Nat → Prop) (d k A W : Nat)
    (good : ∀ x, P x → Passed d x)
    (vis : ∀ x, P x → Visits d k A W x) :
    (k+1)*tally (fun i => P (2^d+i)) (2^d) ≤ W := by
  let R := fun i v => P (2^d+i) ∧ ∃ s≤d, run (2^d+i) s=A+v
  have row (i : Nat) : (k+1)*bit (P (2^d+i)) ≤ tally (R i) W := by
    by_cases h : P (2^d+i)
    · obtain ⟨t,r,b⟩ := vis _ h
      rw [show bit (P (2^d+i))=1 by simp [bit,h],Nat.mul_one]
      have v : tally (fun _ => True) (k+1) ≤ 1*tally (R i) W := by
        apply sumCover _ _ (fun v j => run (2^d+i) (t j)=A+v)
        · intro j hj _
          obtain ⟨s,l,u⟩ := r j (by omega)
          exact ⟨run (2^d+i) (t j)-A,by omega,⟨h,t j,s,by omega⟩,by omega⟩
        · intro v _ _
          apply FloorUnion.cover _ (fun _ j => run (2^d+i) (t j)=A+v)
          · exact fun _ _ e => ⟨0,by decide,e⟩
          · intro _ _ j hj l hl e f
            exact b j (by omega) l (by omega) (e.trans f.symm)
      rwa [flat,Nat.one_mul] at v
    · simp [bit,h]
  have q := HubVariance.mono _ _ (2^d) (fun i _ => row i)
  unfold tally at q ⊢
  rw [TripleAverage.scale,TripleAverage.swap (fun i v => bit (R i v))] at q
  apply Nat.le_trans q
  conv => rhs; rw [← flat W]
  unfold tally
  apply HubVariance.mono
  intro v _
  rw [show bit True=1 by simp [bit]]
  apply FloorUnion.cover _ (fun _ i => R i v)
  · exact fun _ _ e => ⟨0,by decide,e⟩
  · rintro _ _ i _ j _ ⟨p,s,hs,e⟩ ⟨q,t,ht,f⟩
    apply Classical.byContradiction
    intro ne
    exact disjoint (good _ p) (good _ q) (by omega) hs ht (e.trans f.symm)

theorem candidates (d k A W : Nat) :
    (k+1)*tally (fun i => Candidates (2^d+i) ∧ Visits d k A W (2^d+i)) (2^d) ≤ W := by
  let P := fun x => Candidates x ∧ 2^d≤x ∧ Visits d k A W x
  have h : ∀ x, P x → Passed d x := by
    rintro x ⟨⟨u,c⟩,l,_⟩
    unfold GuardTwo.Four at u
    exact ⟨by omega,restrict c ((Nat.le_log2 (by omega)).mpr l)⟩
  simpa [P] using pack P d k A W h (fun _ p => p.2.2)

theorem consecutive (d k A W : Nat) (depth : k≤d) :
    (k+1)*tally (fun i => Passed d (2^d+i) ∧
      (∀ s≤k, A≤run (2^d+i) s ∧ run (2^d+i) s<A+W) ∧
      ∀ s≤k, ∀ t≤k, run (2^d+i) s=run (2^d+i) t → s=t) (2^d) ≤ W := by
  apply pack (fun x => Passed d x ∧ (∀ s≤k, A≤run x s ∧ run x s<A+W) ∧
    ∀ s≤k, ∀ t≤k, run x s=run x t → s=t) d k A W (fun _ p => p.1)
  exact fun _ p => ⟨id,fun s hs => ⟨Nat.le_trans hs depth,p.2.1 s hs⟩,p.2.2⟩

end GuardPacking
