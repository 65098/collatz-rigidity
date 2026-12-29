-- Lean 4.19.0 and 4.30.0-rc2. No limit or density imported.
import MovingFrame
import Proofs.SharedShell
import StableBasin
namespace BranchFrame
open PrimitiveRoots ForwardFloors StableBasin SharedShell WindowCatch MovingFrame
open CrossScale Clock24 WordCover OddCharge Classical

def Kept (b d B m t M : Nat) (U : Nat → Nat) (x : Nat) :=
  Base b x ∧ Falling B m x ∧ 5*d≤4*odds x (3*d) ∧ ¬Seen x t M U

def Loss (d t M : Nat) (U : Nat → Nat) (x : Nat) :=
  4*odds x (3*d)<5*d ∨ Seen x t M U

theorem bad (B d m : Nat) (h : 378*(B+m)≤d+1) :
    2^B*shell (Miss B (d+1) 0 m) d ≤ 88*2^d := by
  have p := uniform B (d+1) 0 m (by unfold depth;omega)
  rw [Nat.add_zero,SharedShell.cut,Nat.mul_add,Nat.pow_succ] at p
  omega

theorem split (b d B m t M : Nat) (U : Nat → Nat) :
    shell (Base b) d ≤ shell (Kept b d B m t M U) d +
      shell (Miss B (d+1) 0 m) d + shell (Loss d t M U) d := by
  unfold shell tally
  rw [← TripleAverage.add,← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  dsimp only
  by_cases p : Base b (2^d+i)
  · by_cases q : Miss B (d+1) 0 m (2^d+i)
    · rw [bit,if_pos p,bit,bit,if_pos q];omega
    by_cases r : Loss d t M U (2^d+i)
    · simp [bit,p,r,q]
    have k : Kept b d B m t M U (2^d+i) :=
      ⟨p,falls q p.2.1,Nat.le_of_not_gt (fun h => r (.inl h)),fun h => r (.inr h)⟩
    simp [bit,p,k,q,r]
  · simp [bit,p]

theorem retain (b d B m t M C : Nat) (U : Nat → Nat)
    (fit : 378*(B+m)≤d+1) (cost : 704*C≤2^B)
    (base : 2^d≤2*C*shell (Base b) d)
    (loss : 8*C*shell (Loss d t M U) d≤2^d) :
    2^d≤4*C*shell (Kept b d B m t M U) d := by
  have a := Nat.le_trans (Nat.mul_le_mul_right _ cost) (bad B d m fit)
  rw [Nat.mul_assoc] at a loss base ⊢
  have e := Nat.mul_le_mul_left C (split b d B m t M U)
  rw [Nat.mul_add,Nat.mul_add] at e
  omega

#print axioms bad
#print axioms split
#print axioms retain
end BranchFrame
