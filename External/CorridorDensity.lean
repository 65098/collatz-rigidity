-- Lean 4.30.0-rc2. Density bridge required.
import CorridorTest
import RootCorridorDensity
namespace CorridorDensity
open RootCorridorDensity CorridorTest FloorRoot GateTest CrossScale WordCover WordClasses
open Classical

def TestAll :=
  ∀ a : Nat, 1<a → a%4=3 → (a%3=1 ∨ a%9=5) →
  ∀ c L : Nat, ∃ d J R m l B z q W, L≤d ∧ Admissible c d J m l B q W ∧
      screen a c d J R m l B z q < 3^d

theorem characterization : TestAll ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro h x p
    apply Classical.byContradiction
    intro f
    obtain ⟨a,c,L,u,r,t,g⟩ := obstruction ⟨x,p,f⟩
    obtain ⟨d,J,R,m,l,B,z,q,W,b,s,e⟩ := h a u.1 r t c L
    exact Nat.not_lt_of_ge (Nat.le_trans (g d b J m l B z q W s)
      (CorridorTest.compare a c d J R m l B z q)) e
  · intro g a p _ _ c L
    let d := L+48*c+1
    have ex (i : Nat) : ∃ j, 2*2^i≤3^j ∧ 3^j≤6*2^i := by
      induction i with
      | zero => exact ⟨1,by decide⟩
      | succ i ih =>
        obtain ⟨j,u,v⟩ := ih
        rw [Nat.pow_succ]
        by_cases t : 2*(2^i*2)≤3^j
        · exact ⟨j,t,by omega⟩
        · exact ⟨j+1,by rw [Nat.pow_succ];omega,by rw [Nat.pow_succ];omega⟩
    obtain ⟨J,lo,hi⟩ := ex d
    let l : List FlowCover.Cell := [(J,0)]
    let f : Nat → Nat := fun _ => 0
    have h : Admissible c d J 0 l f f f := by
      have t : d<2^d := Nat.lt_two_pow_self
      have e : FlowCover.tree J l 0 0=1 := by simp [l,FlowCover.tree]
      refine ⟨lo,hi,by simp [l],?_,by simp,by simp,by simp [OddCharge.bill]⟩
      rw [e,Nat.mul_one]
      unfold d at *
      omega
    have fin (ks : List Key) : ∃ R, ∀ r≥R,
        total ks (fun v => bit (Candidate a c d J r 0 l f f f v) * 3^(d-v.2))=0 := by
      induction ks with
      | nil => exact ⟨0,fun _ _ => rfl⟩
      | cons v vs ih =>
        obtain ⟨R,b⟩ := ih
        by_cases u : 0<v.1
        · obtain ⟨i,e⟩ := g v.1 u
          refine ⟨R+i,?_⟩
          intro r w
          have no : ¬Candidate a c d J r 0 l f f f v := by
            intro y
            have := y.2.2.2.1 i (by omega)
            omega
          rw [total,b _ (by omega)]
          simp [bit,no]
        · refine ⟨R,?_⟩
          intro r w
          have no : ¬Candidate a c d J r 0 l f f f v := by
            intro y
            have t := y.2.2.2.1 0 (Nat.zero_le _)
            rw [run] at t;omega
          rw [total,b _ w]
          simp [bit,no]
    obtain ⟨R,z⟩ := fin (keys d (2^d) (2^d))
    refine ⟨d,J,R,0,l,f,f,f,f,by unfold d;omega,h,?_⟩
    unfold screen CentralSupport.weight
    rw [z R (Nat.le_refl _),Nat.mul_zero]
    exact Nat.pow_pos (by decide)

#print axioms characterization
end CorridorDensity
