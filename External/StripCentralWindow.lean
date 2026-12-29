-- Lean 4.30.0-rc2. Independent module.
import StripCentralFan
namespace StripCentralWindow
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralSeed StripCentralExact StripCentralJoin StripCentralRate StripCentralFan
open StripPoolLoss StripPoolBandLot StripPoolInverse StripPoolLong
open Classical GuardDualFuture
variable {x P l v m d j H K : ℕ} {S : Finset ℕ}

def gap (b n q P l v m : ℕ) := budget b n q P l v+m*(P+11)+P+4

theorem family (b0 : 200≤b) (r : Available b n q) (p : 0<z) (u : z%3≠0)
    (h : 1≤P) (a : m+2≤A) (l0 : 0<l) (w : A≤2^l) (e : b+3*A≤2^(5*v))
    (j : 2*A+gap b n q P l v m≤k) :
    ∃ S : Finset ℕ,S.card=2^m ∧ ∀ x∈S,∃ t,Rise P z x A t ∧ k≤t ∧ t≤k+3 := by
  obtain ⟨x,t,g,_,c⟩ := paid b0 r p u h (show 0<A-m-1 by omega) v l0 (by omega) (by omega)
  obtain ⟨V,L,Y⟩ := spread h p (by omega) g m
  unfold gap at j
  obtain ⟨S,I,l⟩ := equalize h p (by omega) Y (k:=k) (by omega)
  rw [show A-m-1+m+1=A by omega] at l
  exact ⟨S,I.trans L,l⟩

theorem same (f : ∀ x∈S,∃ t,Rise P z x A t ∧ k≤t ∧ t≤k+3) :
    ∃ t,k≤t ∧ t≤k+3 ∧ ∃ V⊆S,S.card≤4*V.card ∧ ∀ x∈V,Rise P z x A t := by
  choose! T g l u using f
  obtain ⟨t,I,h⟩ := chooseBin S T (Icc k (k+3)) ⟨k,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    (fun i W => mem_Icc.mpr ⟨l i W,u i W⟩)
  rw [Nat.card_Icc,show k+3+1-k=4 by omega] at h
  refine ⟨t,(mem_Icc.mp I).1,(mem_Icc.mp I).2,_,filter_subset ..,h,?_⟩
  intro i E
  obtain ⟨U,rfl⟩ := mem_filter.mp E
  exact g _ U

theorem highpay (g : ∀ i<t,run x i%2=1 → H≤run x i) :
    (3*(H:ℝ)+1)*toll x t≤odds x t := by
  induction t with
  | zero => simp [toll,odds]
  | succ t ih =>
    have a := ih (fun i I => g i (by omega))
    rw [show toll x (t+1)=toll x t+(if run x t%2=0 then 0 else 1/(3*(run x t:ℝ)+1))
      by unfold toll;rw [sum_range_succ],odds,mul_add,Nat.cast_add]
    apply add_le_add a
    by_cases u : run x t%2=0
    · simp [u]
    have c : run x t%2=1 := by omega
    rw [if_neg u,c,Nat.cast_one,←mul_div_assoc,mul_one,div_le_one (by positivity)]
    have h : (H:ℝ)≤run x t := by exact_mod_cast g t (Nat.lt_succ_self t) c
    linarith

theorem pay (g : Rise P z x A t) (h : A≤2^P) (d : K+1≤z) :
    ((K:ℝ)+1)*toll x t≤1 := by
  have c := highpay g.2.2.2.2.2
  rw [g.2.2.2.1] at c
  have a : (K+1)*A≤2^P*z := by rw [mul_comm];exact Nat.mul_le_mul h d
  have b : ((K:ℝ)+1)*A≤(2:ℝ)^P*z := by exact_mod_cast a
  push_cast at c
  apply le_of_mul_le_mul_left _ (by positivity : 0<(3*((2:ℝ)^P*z)+1))
  linarith only [mul_le_mul_of_nonneg_left c (by positivity : 0≤(K:ℝ)+1),b,
    show 0≤(2:ℝ)^P*z by positivity]

theorem close (r : Rise P z x A t) (s : Rise P z y A t) (h : A≤2^P)
    (d : K+1≤z) : Close K x y := by
  have l {x y : ℕ} (g : Rise P z x A t) (b : Rise P z y A t) :
      K*x≤(K+1)*y := by
    have v := tight (pay b h d)
    have w := OddCharge.ordered x t
    unfold OddCharge.base OddCharge.top at w
    rw [b.2.2.1,b.2.2.2.1] at v
    rw [g.2.2.1,g.2.2.2.1] at w
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^A)
    linarith only [v,Nat.mul_le_mul_left K w]
  exact ⟨l r s,l s r⟩
#print axioms family
#print axioms same
#print axioms close
#print axioms pay
end
end StripCentralWindow
