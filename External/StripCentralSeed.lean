-- Lean 4.30.0-rc2. Upstream general-target frozen core, coupled to a bounded one-odd-step seed.
import StripPoolBandLot
import Erdos1135.ND.PositiveDensity.GeneralTargetPositiveDensity
namespace StripCentralSeed
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

def caps (j : ℕ) := 16+j/100

theorem active (U : State) (b0 : 32^5≤U.floor) (C : ℕ)
    (mix : Tao.syracFineScaleMixingAt 6 (C:ℝ))
    (s : explicitLogarithmicSeedGeneration U.floor C≤n)
    (h : (255/256 : ℝ)≤ U.coreMarkedSequence caps ndRootCoreWidth n)
    (one : U.denominator=1) {j : ℕ} (v : n≤j) :
    ∃ i, U.forwardCore caps ndRootCoreWidth j i := by
  classical
  have cp : ∀ i,caps i≤17*(i+1) := by intro i;unfold caps;omega
  have w := explicit_core_marked_difference (Nat.cast_nonneg C) mix U b0 caps 17 16 cp
    (fun _ => le_rfl) v
  have l := explicitCoreVariationTail_logarithmic_budget (by omega : 1≤U.floor) C 16
    (Nat.cast_nonneg C) le_rfl s
  rw [one,one_mul] at w
  have pos : 0<U.coreMarkedSequence caps ndRootCoreWidth j := by linarith [(abs_le.mp (w.trans l)).1]
  by_contra! g
  letI := (U.forwardIterate caps j).state.labelFintype
  unfold coreMarkedSequence forwardCoreMarkedMass at pos
  simp only [g, ↓reduceIte, sum_const_zero, lt_self_iff_false] at pos

theorem seed (b0 : 2^80≤b) (n : ℕ) :
    ∃ q y, ∀ (r : ℕ) (o : Odd r) (h : 16^b≤r), r%3^q=y%3^q →
      (255/256:ℝ) ≤ (ndRootCoreSingletonState b r (by omega) o h).coreMarkedSequence
        caps ndRootCoreWidth n := by
  let k := explicitSeedFloor b n / 4
  have hk : 1≤k := by have := explicitSeedFloor_bounds b n; unfold k;omega
  obtain ⟨y,o,h,_,_,_,d⟩ := exists_generalTarget_core_sequence_seed (a:=1)
     (by decide) (by decide) b0 n
  let q := ndRootCoreBackwardConductor b k n
  refine ⟨q,y,?_⟩
  intro r u w E
  have eq : (r:ZMod (3^q))=(y:ZMod (3^q)) := by
    calc
      _ = ((r%3^q:ℕ):ZMod (3^q)) := by simp
      _ = ((y%3^q:ℕ):ZMod (3^q)) := by rw [E]
      _ = _ := by simp
  unfold coreMarkedSequence at d ⊢
  rw [explicit_forward_floor] at d ⊢
  change _ ≤ (ndRootCoreSingletonState b r (by omega) u w).forwardCoreMarkedMass caps ndRootCoreWidth n k _ 
  rw [rootCoreSingletonState_markedMass_eq_backwardMark _ _ _ _ _ _ _ _ _ hk]
  change _ ≤ (ndRootCoreSingletonState b y (by omega) o h).forwardCoreMarkedMass caps ndRootCoreWidth n k _ at d
  rw [rootCoreSingletonState_markedMass_eq_backwardMark _ _ _ _ _ _ _ _ _ hk] at d
  exact d.trans_eq (congrArg (ndRootCoreBackwardMark b caps ndRootCoreWidth k n) eq.symm)

theorem steer (_p : 0<z) (m : z%3≠0) (q y l : ℕ) :
    ∃ r e,Odd r ∧ r%3^q=y%3^q ∧ 2^l*z≤r ∧ 0<e ∧
    e≤2*(l+3)*3^q+2 ∧ 3*r+1=2^e*z := by
  have h : ∃ t f,0<f ∧ f≤2 ∧ 3*t+1=2^f*z := by
    by_cases v : z%3=1
    · exact ⟨4*z/3,2,by decide,by decide,by norm_num;omega⟩
    exact ⟨2*z/3,1,by decide,by decide,by norm_num;omega⟩
  obtain ⟨t,f,a,d,u⟩ := h
  obtain ⟨i,hi⟩ := generalTargetRoot_residue_surjective t q ⟨y%3^q,Nat.mod_lt _ (by positivity)⟩
  let j := i.val+(l+2)*3^q
  have hl : l+2≤j := by
    have w := Nat.mul_le_mul_left (l+2) (show 1≤3^q by exact Nat.pow_pos (by decide))
    unfold j;omega
  have hz : j≤(l+3)*3^q := by unfold j;rw [show l+3=l+2+1 by omega,add_mul (l+2) 1,one_mul];omega
  have cl : 3*ndGeneralTargetRoot t j+1=2^(2*j+f)*z := by
    rw [generalTargetRoot_cleared,u,pow_add 2 (2*j),pow_mul 2 2 j,show (2:ℕ)^2=4 by decide,←mul_assoc]
  refine ⟨_,_,generalTargetRoot_odd t j (by omega),?_,?_,by omega,?_,cl⟩
  · have g : ndGeneralTargetRoot t i.val%3^q=y%3^q := congrArg Fin.val hi
    exact (generalTargetRoot_modEq_of_period t q i.val (l+2)).symm.trans (show Nat.ModEq _ _ y from g)
  · have g := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) (by omega : l+2≤2*j+f))
    rw [pow_add] at g
    linarith only [g,cl,show 0<2^l*z by positivity]
  · rw [mul_assoc 2];omega
#print axioms active
#print axioms seed
#print axioms steer
end
end StripCentralSeed
