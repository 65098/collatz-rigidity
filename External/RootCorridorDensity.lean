-- Lean 4.30.0-rc2 only. Uses the external Mazur theorem for each odd unit.
import RootCorridor
import FloorRootDensity
namespace RootCorridorDensity
open FloorRoot FloorBand FloorRootDensity RootCorridor CentralSupport WordCover OddCharge
open Classical

def Admissible (c d J m : Nat) (l : List FlowCover.Cell) (B q W : Nat → Nat) :=
  2*2^d≤3^J ∧ 3^J≤6*2^d ∧ l≠[] ∧ 48*c*FlowCover.tree J l 0 0 < 3^J ∧
  (∀ j<m, 2*q j≤3*B j+4) ∧
  (∀ j<m, q j*(2*2^d)<(3*B j+4)*W j) ∧ 4*(8*c)*bill W m ≤ 2^d

noncomputable def budget (a c d J m : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat) :=
  (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
      (fun v => bit (Restricted a c d J l B z q m v))

theorem obstruction (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ a c L : Nat, Minimum a ∧ a%4=3 ∧ (a%3=1 ∨ a%9=5) ∧
    ∀ d≥L, ∀ J m l B z q W, Admissible c d J m l B q W →
      3^d ≤ budget a c d J m l B z q := by
  obtain ⟨a,u,r,t⟩ := minimum h
  obtain ⟨c,L,g⟩ := shell a (by omega) u.2.1
  refine ⟨a,c,L+9*steps c+4*a+8*c+1,u,r,t,?_⟩
  intro d p J m l B z q W data
  obtain ⟨lo,hi,e,cheap,cap,size,small⟩ := data
  have v : d<2^d := Nat.lt_two_pow_self
  apply RootCorridor.necessary a c d J m l B z q W u (by omega) lo hi _
    e cheap cap size small (g _ (by omega))
  intro s f
  have w : s<2^s := Nat.lt_two_pow_self
  unfold cost delta at f
  apply Nat.lt_of_not_ge
  intro j
  let k := 2*s-d+(d-2*s)
  have b := Nat.mul_le_mul (show 8*c+1≤2*k by unfold k;omega) (show d≤2*k by unfold k;omega)
  change k*k ≤ _ at f
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_mul_mul_comm] at b
  rw [Nat.mul_assoc] at f
  omega

#print axioms obstruction
end RootCorridorDensity
