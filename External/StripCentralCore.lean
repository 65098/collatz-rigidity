-- Lean 4.30.0-rc2. Independent module.
import StripCentralPath
namespace StripCentralCore
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralPath
variable {R : ℕ}

theorem init (U : State) (K : ℕ) (i : (U.next K).state.Label) :
    (U.next K).state.root i % 3 ≠ 0 := by
  have l (v) : 16^U.floor≤U.state.root v :=
    (Nat.pow_le_pow_right (by decide) (U.floor_le_base v)).trans (U.state.rootLower v)
  have h := ndGeom2PredictableRootSideUnitChildIncidence_sourceDigit_eq U.state.root_odd
    (by have := U.floor_twoHundred;omega) l i
  have c : IsUnit (((U.next K).state.root i:ℕ):ZMod (3^1)) := by
    exact h.symm ▸ (show IsUnit (ndGeom2PredictableRootSideUnitChildIncidenceDigit i) from i.2.2.1.2)
  intro H
  have hz : (((U.next K).state.root i:ℕ):ZMod (3^1))=0 := by
    rw [pow_one, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero H
  rw [pow_one] at hz c
  exact c.ne_zero hz

theorem unit (U : State) (cap : ℕ → ℕ) (j : ℕ)
    (i : (U.forwardIterate cap (j+1)).state.Label) :
    (U.forwardIterate cap (j+1)).state.root i%3≠0 := by
  induction j generalizing U cap with
  | zero => exact init U (cap 0) i
  | succ j ih => exact ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) i

theorem one (U : State) (K : ℕ) (i : (U.next K).state.Label)
    (h : 32^5≤U.floor) (v : ndGeom2PredictableRootSideUnitChildIncidenceDepth i≤U.floor+ndRootCoreWidth U.floor)
    (r : 16^U.floor*R≤U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel i)) :
    let w := ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord i
    Safe R ((U.next K).state.root i)
      (U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel i))
      w.length (Tao.taoTupleWeight w) := by
  intro w
  let p := U.forwardRootPath (fun _ => K) 1 i
  have a : p.word=w.reverse := by
    simp [p,forwardRootPath_word_eq_reverse,forwardWord,forwardFirstIncidence,forwardAncestor,w]
  have b : p.depth≤4*U.floor := by
    rw [←p.word_length,a,List.length_reverse]
    unfold w
    rw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
    have c := (rootCoreWidth_guard h).2.trans (ndGeom2ShiftedWideSymmetricWidth_le_base _)
    omega
  have t := segment (R:=R) p (by
    apply le_trans _ r
    rw [show (16:ℕ)=2^4 by decide,←pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b))
  rw [a,List.length_reverse,Tao.taoTupleWeight_reverse] at t
  exact t

theorem safe (U : State) (cap : ℕ → ℕ) (j : ℕ)
    (i : (U.forwardIterate cap j).state.Label)
    (h : 32^5≤U.floor) (c : U.forwardCore cap ndRootCoreWidth j i)
    (r : 16^U.floor*R≤U.state.root (U.forwardAncestor cap j i)) :
    Safe R ((U.forwardIterate cap j).state.root i)
      (U.state.root (U.forwardAncestor cap j i)) (U.forwardWord cap j i).length
      (Tao.taoTupleWeight (U.forwardWord cap j i)) := by
  induction j generalizing U cap with
  | zero =>
    have u := (Nat.le_mul_of_pos_left R (show 0<16^U.floor by positivity)).trans r
    simpa [Safe,forwardIterate,forwardWord,forwardAncestor,Tao.taoTupleWeight,run,odds] using u
  | succ j ih =>
    let y := U.forwardFirstIncidence cap j i
    have e := one (R:=R) U (cap 0) y h c.2.1 r
    have k : 16^(U.next (cap 0)).floor*R ≤ (U.next (cap 0)).state.root y := by
      change 16^(U.floor+U.floor/100)*R≤_
      rw [add_comm,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left _ r).trans (U.next_root_ge_sixteenPow_mul_parent _ y)
    have t := ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) i
      (by change _≤U.floor+U.floor/100;omega) c.2.2 k
    rw [forwardWord,List.length_append,Tao.taoTupleWeight_append,add_comm (List.length _),add_comm (Tao.taoTupleWeight _)]
    exact append t e
#print axioms safe
#print axioms unit
end
end StripCentralCore
