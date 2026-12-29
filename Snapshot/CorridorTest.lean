-- Finite predicate version, Lean 4.19 and 4.30.0-rc2.
import RootCorridor
namespace CorridorTest
open CrossScale Clock24 FloorRoot RootCorridor RootLedger FloorBand FloorUnion
open CentralSupport WordClasses WordCover FloorVisits OddCharge
open Classical

def Future (a R b : Nat) :=
  (∀ i≤R, a≤run b i) ∧
  (∀ i≤R, ∀ y<a, ∀ j≤R, run y j=run b i →
    y%3=0 ∧ (y%2=1 → 2*a≤3*y+1)) ∧
  ∀ i≤R, run b i=a → i=0 ∨ run b (i-1)=2*a

theorem future {a b R : Nat} (h : Corridor a b) : Future a R b := by
  refine ⟨fun i _ => h.1 i,?_,?_⟩
  · intro i _ y l j _ e
    have g := h.2.1 i y j
    exact ⟨by by_cases u : y%3=0; · exact u
              have := g u e;omega,
      fun o => h.2.2.1 i y j o e⟩
  · intro i _ e
    cases i with
    | zero => exact .inl rfl
    | succ i =>
      right
      have := h.1 i
      rw [run] at e
      rw [Nat.add_sub_cancel]
      unfold T at e;split at e <;> omega

def Candidate (a c d J R m : Nat) (l : List FlowCover.Cell)
    (B z q : Nat → Nat) (v : Key) :=
  (∃ i<2^d, Test (radius d (steps c)) (9*steps c) R (2^d+i) ∧
    ¬FlowCover.Covered J l (2^d+i) ∧ key d (2^d+i)=v) ∧
  cost d v.2≤2*c*d ∧
  (∀ j<m, ∀ t≤R, ¬MobileLedger.Pay ⟨B j,z j,t,q j⟩ d v) ∧ Future a R v.1

noncomputable def screen (a c d J R m : Nat) (l : List FlowCover.Cell)
    (B z q : Nat → Nat) :=
  (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
    (fun v => bit (Candidate a c d J R m l B z q v))

theorem compare (a c d J R m : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat) :
    (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
      (fun v => bit (Restricted a c d J l B z q m v)) ≤ screen a c d J R m l B z q := by
  unfold screen
  apply Nat.mul_le_mul_left
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons v ks ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    by_cases h : Restricted a c d J l B z q m v
    · obtain ⟨p,⟨_,_,_,u⟩,_⟩ := h
      obtain ⟨i,r,g,t,e⟩ := p.1
      have q1 : Candidate a c d J R m l B z q v :=
        ⟨⟨i,r,⟨fun y w j _ s => g.1 ⟨y,w,j,s⟩,g.2⟩,t,e⟩,p.2.1,
          fun j h' t _ r => p.2.2.2.1 j h' ⟨t,r⟩,future u⟩
      simp [bit,q1]
      split <;> omega
    · simp [bit,h]

#print axioms compare
end CorridorTest
