-- Lean 4.19.0. Uses ArmCut and AdjacentCycle. F and G can contain repetitions.
import ArmCut
import AdjacentCycle
namespace AdjacentPacking
open CrossScale Clock24 FloorRoot PairTrace PairDelay AdjacentCycle ArmCut
open OddCharge PrimitiveRoots Classical WordCover

theorem exactArms {x y : Nat} : AdjacentCycle.Event x y ↔
    ∃ z v, Edge z v ∧ Arm z x ∧ Arm v y := by
  constructor
  · rintro ⟨i,j,p,q,w⟩
    obtain ⟨a,b,_⟩ := entryIff.mp ⟨p,q,Nat.ne_of_lt w.2.2.2⟩
    exact ⟨_,_,w,⟨i,a,rfl⟩,⟨j,b,rfl⟩⟩
  · rintro ⟨z,v,w,⟨i,a,rfl⟩,⟨j,b,rfl⟩⟩
    have e : run (run x i) 1=run y j := by
      have h := w.1
      have g := w.2.1
      rw [run,run]
      unfold T;split <;> omega
    obtain ⟨t,h,r⟩ := a.1
    have u := CycleArms.reverse h r 1
    rw [e] at u
    obtain ⟨p,q,_⟩ := entryIff.mpr ⟨a,b,Nat.ne_of_lt w.2.2.2,u,⟨1,e⟩⟩
    exact ⟨i,j,p,q,w⟩

noncomputable def mass (N : Nat) (F : Nat → Nat) (z : Nat) :=
  tally (fun i => Arm z (F i)) N

def Small (N M : Nat) (F G : Nat → Nat) (R S : Nat) :=
  ∀ z v, Edge z v → mass N F z ≤ R ∨ mass M G v ≤ S

theorem sparse (N M : Nat) (F G : Nat → Nat) (R S : Nat)
    (h : Small N M F G R S) :
    pairs N M (fun i j => AdjacentCycle.Event (F i) (G j)) ≤ M*R+N*S := by
  let A := fun i j => ∃ z v, Edge z v ∧ Arm z (F i) ∧ Arm v (G j) ∧ mass N F z ≤ R
  let B := fun i j => ∃ z v, Edge z v ∧ Arm z (F i) ∧ Arm v (G j) ∧ mass M G v ≤ S
  have col (j : Nat) : tally (fun i => A i j) N ≤ R := by
    by_cases e : ∃ i, A i j
    · obtain ⟨i,z,v,w,_,p,c⟩ := e
      apply Nat.le_trans _ c
      unfold mass tally; apply HubVariance.mono
      intro b _
      by_cases u : A b j
      · rw [bit,if_pos u]
        obtain ⟨z',v',w',q,p',_⟩ := u
        have := disjoint p p'
        have := w.2.1
        have := w'.2.1
        rw [show z=z' by omega];simp [bit,q]
      · simp [bit,u]
    · have r (i) : ¬ A i j := fun p => e ⟨i,p⟩
      simp only [tally,bit,if_neg (r _),Competition.empty,Nat.zero_le]
  have row (i : Nat) : tally (B i) M ≤ S := by
    by_cases e : ∃ j, B i j
    · obtain ⟨j,z,v,w,p,_,c⟩ := e
      apply Nat.le_trans _ c
      unfold mass tally; apply HubVariance.mono
      intro b _
      by_cases u : B i b
      · rw [bit,if_pos u]
        obtain ⟨z',v',w',p',q,_⟩ := u
        have := disjoint p p'
        have := w.2.1
        have := w'.2.1
        rw [show v=v' by omega];simp [bit,q]
      · simp [bit,u]
    · have r (j) : ¬ B i j := fun p => e ⟨j,p⟩
      simp only [tally,bit,if_neg (r _),Competition.empty,Nat.zero_le]
  have budget (f : Nat → Nat) (m k : Nat) (b : ∀ i, f i≤k) : bill f m≤m*k := by
    induction m with
    | zero => simp [bill]
    | succ n ih => rw [bill,Nat.succ_mul];exact Nat.add_le_add ih (b _)
  have u : pairs N M A ≤ M*R := by
    unfold pairs
    rw [TripleAverage.swap (fun i j => bit (A i j))]
    exact budget _ _ _ col
  have v : pairs N M B ≤ N*S := budget _ _ _ row
  apply Nat.le_trans _ (Nat.add_le_add u v)
  unfold pairs;rw [← TripleAverage.add];apply HubVariance.mono
  intro i _
  rw [← TripleAverage.add];apply HubVariance.mono
  intro j _
  by_cases p : AdjacentCycle.Event (F i) (G j)
  · rw [bit,if_pos p]
    obtain ⟨z,v,w,a,b⟩ := exactArms.mp p
    rcases h z v w with t|t
    · have f : A i j := ⟨z,v,w,a,b,t⟩
      simp [bit,f]
    · have f : B i j := ⟨z,v,w,a,b,t⟩
      simp [bit,f]
  · simp [bit,p]
#print axioms exactArms
#print axioms sparse
end AdjacentPacking
