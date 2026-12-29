-- Lean 4.30.0-rc2. Independent module.
import StripCentralSeed
namespace StripCentralPath
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

variable {x R d : ℕ}
def Safe (R x z d t : ℕ) := run x t=z ∧ odds x t=d ∧ ∀ i≤t,R≤run x i

theorem append {u c : ℕ} (l : Safe R x y d t) (r : Safe R y z c u) :
    Safe R x z (d+c) (t+u) := by
  refine ⟨by rw [shifted,l.1,r.1], by rw [ChargeLanding.splitOdds,l.1,l.2.1,r.2.1],?_⟩
  intro i I
  by_cases h : i≤t
  · exact l.2.2 i h
  rw [show i=t+(i-t) by omega,shifted,l.1]
  exact r.2.2 _ (by omega)

theorem above (a : Odd x) (w : 2^d*R≤(Tao.syracuse^[d]) x) :
    Safe R x ((Tao.syracuse^[d]) x) d (Tao.taoTupleWeight (Tao.syracuseValuationPNatList d x a)) := by
  induction d generalizing x R with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul] at w
    simpa [Safe,Tao.taoTupleWeight,Tao.syracuseValuationPNatList,run,odds] using w
  | succ d ih =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc] at w
    have g := ih (R:=2*R) (Tao.syracuse_odd x) w
    have f : 2*R≤Tao.syracuse x := by simpa [run] using g.2.2 0 (Nat.zero_le _)
    let k := Tao.syracuseExponent x
    have p : 0<k := Tao.syracuseExponent_pos_of_odd a
    have eq : 3*x+1=2^k*Tao.syracuse x := (Tao.two_pow_syracuseExponent_mul_syracuse x).symm
    have e : x%2=1 := Nat.odd_iff.mp a
    have h : Safe R x (Tao.syracuse x) 1 k := by
      obtain ⟨j,jh⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      rw [jh] at eq ⊢
      obtain ⟨u,v,_,l⟩ := front e eq
      refine ⟨u,v,?_⟩
      intro i I
      rcases Nat.eq_zero_or_pos i with rfl|i0
      · rw [run]
        have a0 := Nat.mul_le_mul_right (Tao.syracuse x)
          (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j+1 by omega))
        rw [pow_one] at a0
        have a1 := a0.trans_eq eq.symm
        omega
      rcases eq_or_lt_of_le I with rfl|o
      · rw [u];omega
      exact (show R≤2*Tao.syracuse x by omega).trans (l i i0 o)
    have c : Safe R (Tao.syracuse x) _ _ _ := ⟨g.1,g.2.1,fun i I => (show R≤2*R by omega).trans (g.2.2 i I)⟩
    rw [Function.iterate_succ_apply]
    have e0 := append h c
    rw [add_comm 1 d] at e0
    exact e0

theorem segment {x z : ℕ} (p : NDGeom2RootSideSyracusePath x z)
    (w : 2^p.depth*R≤z) : Safe R x z p.word.length (Tao.taoTupleWeight p.word) := by
  have l := above (d:=p.depth) (R:=R) p.sourceOdd (by rw [p.terminal_eq];exact w)
  rwa [p.terminal_eq,p.valuation_eq,←p.word_length] at l
#print axioms segment
#print axioms append
end
end StripCentralPath
