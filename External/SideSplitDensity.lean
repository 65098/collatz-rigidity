-- External bridge, Lean 4.30.0-rc2. SideSplit and TwinDensity.
import SideSplit
import TwinDensity
namespace SideSplitDensity
open SideSplit CrossScale Clock24 FloorRoot PrimitiveRoots GateTest TwinDensity
open TwinMinimum StableEntry OddCharge WordCover Classical PortMinimum

def Group (a B W : Nat) (Q : Nat → Prop) (x : Nat) :=
    GuardedHigh a B x ∧ Hits W x ∧ Q x

theorem positive {a B W b : Nat} {Q : Nat → Prop}
    (g : ∀ x, Hits a x → Guard a x) (p : Witness a B W b Q) :
    ∃ C L : Nat, ∀ N≥L, N≤C*tally (fun i => Group a B W Q (N+i)) N := by
  obtain ⟨C,L,h⟩ := FloorRootDensity.shell b p.1 p.2.1
  refine ⟨C,L,?_⟩
  intro N l
  have z : N≤C*tally (fun i => Hits b (N+i)) N := h N l
  apply Nat.le_trans z
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases r : Hits b (N+i)
  · obtain ⟨s,t,u,v⟩ := p.2.2 _ r
    have y : Group a B W Q (N+i) := ⟨⟨s,g _ s,u⟩,t,v⟩
    simp [bit,r,y]
  · simp [bit,r]

def Both (a B : Nat) := ∃ W C L : Nat, ∀ N≥L,
  N≤C*tally (fun i => Group a B W (Strict a) (N+i)) N ∧
  N≤C*tally (fun i => Group a B W (fun x => ¬Strict a x) (N+i)) N

theorem splitMass {a w : Nat} (u : a%3≠0) (s : Side a w)
    (g : ∀ x, Hits a x → Guard a x) (B : Nat) : Both a B := by
  obtain ⟨j,y,b,d,_,_,_,_,f,r⟩ := SideSplit.fork u s B
  obtain ⟨C,L,h⟩ := positive g f
  obtain ⟨D,M,k⟩ := positive g r
  exact ⟨_,C+D,L+M,fun N l =>
    ⟨Nat.le_trans (h N (by omega)) (Nat.mul_le_mul_right _ (by omega)),
     Nat.le_trans (k N (by omega)) (Nat.mul_le_mul_right _ (by omega))⟩⟩

theorem ordinary (B : Nat) : Both 1 B := by
  apply splitMass (by decide) SideSplit.ordinary _ B
  intro x _ t y i o _
  omega

theorem cyclic {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) (B : Nat) :
    Both a B :=
  splitMass m.2.1 (sides m p ret).2 (fun _ h => protect m h) B

noncomputable def mass (a B N : Nat) (Q : Nat → Prop) :=
  tally (fun i => GuardedHigh a B (N+i) ∧ Q (N+i)) N

theorem deficit {a B : Nat} (h : Both a B) :
    ∃ C L : Nat, ∀ N≥L,
      N≤C*mass a B N (fun x => ¬Strict a x) ∧
      C*mass a B N (fun x => ¬Strict a x)+N ≤ C*mass a B N (fun _ => True) := by
  obtain ⟨W,C,L,g⟩ := h
  refine ⟨C,L,?_⟩
  intro N l
  obtain ⟨p,q⟩ := g N l
  constructor
  · apply Nat.le_trans q
    apply Nat.mul_le_mul_left
    unfold mass tally
    apply HubVariance.mono
    intro i _
    unfold Group bit
    split <;> split <;> simp_all
  · apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) p)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold mass tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases u : GuardedHigh a B (N+i) <;> by_cases v : Strict a (N+i) <;>
      simp [bit,Group,u,v] <;> split <;> omega
#print axioms ordinary
#print axioms cyclic
#print axioms deficit
end SideSplitDensity
