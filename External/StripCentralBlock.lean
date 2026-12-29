-- Lean 4.30.0-rc2. Independent module.
import StripCentralCore
namespace StripCentralBlock
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralPath StripCentralSeed
variable {x d u R j P : ℕ}

def Rise (P z x d t : ℕ) :=
  x%3≠0 ∧ x%2=1 ∧ run x t=z ∧ odds x t=d ∧
  (∀ i<t,2*z≤run x i) ∧ (∀ i<t,run x i%2=1 → 2^P*z≤run x i)

def base (b j : ℕ) := ∑ i∈range j,explicitSeedFloor b i
def width (b j : ℕ) := ∑ i∈range j,ndRootCoreWidth (explicitSeedFloor b i)
def fee (b q P : ℕ) := 2*(4*b+P+3)*3^q+2

theorem base_eq (U : State) (cap : ℕ → ℕ) (j : ℕ) : U.coreBaseSum cap j=base U.floor j := by
  have eq (V : State) (f : ℕ → ℕ) (m : ℕ) : V.coreBaseSum f m = V.coreWidthSum f id m := by
    induction m generalizing V f with
    | zero => rfl
    | succ a ih => rw [coreBaseSum,coreWidthSum,ih];rfl
  rw [eq,coreWidthSum_eq_sum]
  simp only [id_eq,explicit_forward_floor,base]

theorem width_eq (U : State) (cap : ℕ → ℕ) (j : ℕ) :
    U.coreWidthSum cap ndRootCoreWidth j=width U.floor j := by
  rw [coreWidthSum_eq_sum]
  simp only [explicit_forward_floor,width]

theorem diff (h : k≤b+A) : ndBalancedTotal k ≤ ndBalancedTotal b+2*A+1 := by
  have w := rootCore_balanced_add_reverse_le k (b+A-k)
  rw [Nat.add_sub_of_le h] at w
  have m := ndBalancedTotal_add_le b A
  have e := ndBalancedTotal_le_two_mul A
  omega

theorem seed_path (p : 0<z) (m : z%3≠0) (P q y b : ℕ) (h : 1≤P) :
    ∃ r e,Odd r ∧ r%3^q=y%3^q ∧ 16^b*(2^P*z)≤r ∧ 0<e ∧
      e≤fee b q P ∧ 3*r+1=2^e*z ∧ run r e=z ∧ odds r e=1 ∧ ∀ i<e,2*z≤run r i := by
  obtain ⟨w,c,o,M,H,u,g,v⟩ := steer p m q y (4*b+P)
  rw [pow_add,pow_mul,show (2:ℕ)^4=16 by decide,mul_assoc] at H
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  obtain ⟨s,d,_,a⟩ := front (Nat.odd_iff.mp o) v
  refine ⟨w,l+1,o,M,H,u,g,v,s,d,?_⟩
  intro i I
  rcases Nat.eq_zero_or_pos i with rfl|ip
  · rw [run]
    exact (Nat.mul_le_mul_right z (by simpa using Nat.pow_le_pow_right (by decide : 0<2) h)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<16^b)).trans H)
  exact a _ ip I

def Dense (b q y n : ℕ) :=
  ∀ (r : ℕ) (o : Odd r) (h : 16^b≤r) (hb : 200≤b), r%3^q=y%3^q →
    (255/256:ℝ) ≤ (ndRootCoreSingletonState b r hb o h).coreMarkedSequence caps ndRootCoreWidth n

def cost (b q P j : ℕ) :=
    4*width b j+ndRootCoreCapSum caps j+2*j+3+fee b q P

theorem block (p : 0<z) (m : z%3≠0) (h : 1≤P) (b0 : 2^80≤b)
    (D : Dense b q y n) (C : ℕ) (mix : Tao.syracFineScaleMixingAt 6 (C:ℝ))
    (s : explicitLogarithmicSeedGeneration b C≤n) (v : n≤j) (g : 0<j) :
    ∃ x d t,Rise P z x d t ∧
      base b j+1≤d+width b j ∧ d≤base b j+width b j+1 ∧
      2*d≤t+cost b q P j ∧ t≤2*d+cost b q P j := by
  obtain ⟨r,e,o,M,H,ep,B,_,hit,ev,high⟩ := seed_path p m P q y b h
  have hb : 200≤b := by omega
  have l : 16^b≤r := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^P*z)).trans H
  let U := ndRootCoreSingletonState b r hb o l
  have hu : U.floor=b := rfl
  obtain ⟨i,u⟩ := active U (by rw [hu];omega) C mix s (D r o l hb M)
    (rootCoreSingletonState_denominator_eq_one ..) v
  let x := (U.forwardIterate caps j).state.root i
  let d := (U.forwardWord caps j i).length
  let t := Tao.taoTupleWeight (U.forwardWord caps j i)
  have a : Safe (2^P*z) x r d t := StripCentralCore.safe U caps j i (by rw [hu];omega) u H
  have X : x%3≠0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
    exact StripCentralCore.unit U caps j i
  have hz : 2*z≤2^P*z := Nat.mul_le_mul_right z (by simpa using Nat.pow_le_pow_right (by decide : 0<2) h)
  refine ⟨x,d+1,t+e,⟨X,Nat.odd_iff.mp ((U.forwardIterate caps j).state.root_odd i),
    by rw [shifted,a.1,hit],by rw [ChargeLanding.splitOdds,a.1,a.2.1,ev],?_,?_⟩,?_⟩
  · intro k K
    by_cases q0 : k≤t
    · exact hz.trans (a.2.2 k q0)
    rw [show k=t+(k-t) by omega,shifted,a.1]
    exact high _ (by omega)
  · intro k K r0
    by_cases q0 : k≤t
    · exact a.2.2 k q0
    have hh : odds r e=1 := ev
    have odd0 : r%2=1 := Nat.odd_iff.mp o
    rw [show k=t+(k-t) by omega,shifted,a.1] at r0
    exact False.elim (by
      have mon (l f : ℕ) (le : l≤f) : odds r l≤odds r f := by
        induction f with
        | zero => simp [show l=0 by omega]
        | succ f ih =>
          rcases eq_or_lt_of_le le with eq|lt
          · rw [eq]
          rw [odds]; exact (ih (by omega)).trans (Nat.le_add_right ..)
      have hl := mon 1 (k-t) (by omega)
      have hx := mon (k-t+1) e (by omega)
      rw [odds,r0] at hx
      rw [odds,run,odd0] at hl
      omega)
  have L := U.forwardCore_depth_band caps ndRootCoreWidth j i u
  have T := U.forwardWord_total_band caps j i
  rw [base_eq,width_eq,hu] at L
  rw [base_eq,hu] at T
  have f := diff L.1
  have g := diff L.2
  unfold cost t d
  omega

#print axioms block
end
end StripCentralBlock
