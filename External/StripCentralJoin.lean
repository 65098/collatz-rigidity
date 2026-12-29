-- Lean 4.30.0-rc2. Independent module.
import StripCentralBlock
namespace StripCentralJoin
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralSeed
variable {x d u R j P a : ℕ}

theorem compose (w : Rise P z y d t) (l : Rise P y x a u) (hy : z≤y) :
    Rise P z x (a+d) (u+t) := by
  refine ⟨l.1,l.2.1,by rw [shifted,l.2.2.1,w.2.2.1],
    by rw [ChargeLanding.splitOdds,l.2.2.1,l.2.2.2.1,w.2.2.2.1],?_,?_⟩
  · intro i I
    by_cases c : i<u
    · exact (Nat.mul_le_mul_left _ hy).trans (l.2.2.2.2.1 _ c)
    rw [show i=u+(i-u) by omega,shifted,l.2.2.1]
    exact w.2.2.2.2.1 _ (by omega)
  · intro i I f
    by_cases c : i<u
    · exact (Nat.mul_le_mul_left _ hy).trans (l.2.2.2.2.2 _ c f)
    rw [show i=u+(i-u) by omega,shifted,l.2.2.1] at f ⊢
    exact w.2.2.2.2.2 _ (by omega) f

def thin (P : ℕ) := fee 0 1 P

theorem single (p : 0<z) (m : z%3≠0) (h : 1≤P) :
    ∃ x t, Rise P z x 1 t ∧ t≤thin P ∧ 2*z≤x := by
  obtain ⟨r,e,o,M,H,ep,B,_,hit,ev,high⟩ := seed_path p m P 1 1 0 h
  have R : 2^P*z≤r := by simpa using H
  have ri : r%3≠0 := by norm_num at M;omega
  refine ⟨r,e,⟨ri,Nat.odd_iff.mp o,hit,ev,high,?_⟩,B,by simpa [run] using high 0 ep⟩
  intro i I a
  rcases Nat.eq_zero_or_pos i with rfl|ii
  · simpa [run] using R
  have mon (l f : ℕ) (le : l≤f) : odds r l≤odds r f := by
    induction f with
    | zero => simp [show l=0 by omega]
    | succ f ih =>
      rcases eq_or_lt_of_le le with eq|lt
      · rw [eq]
      rw [odds]; exact (ih (by omega)).trans (Nat.le_add_right ..)
  have hl := mon 1 i ii
  have hx := mon (i+1) e (by omega)
  rw [odds,a] at hx
  rw [odds,run,Nat.odd_iff.mp o] at hl
  omega

theorem short (p : 0<z) (m : z%3≠0) (h : 1≤P) (a0 : 0<A) :
    ∃ x t, Rise P z x A t ∧ t≤A*thin P := by
  induction A generalizing z with
  | zero => omega
  | succ a ih =>
    obtain ⟨r,e,g,w,v⟩ := single p m h
    rcases Nat.eq_zero_or_pos a with rfl|a0
    · exact ⟨r,e,g,by simpa using w⟩
    obtain ⟨x,t,l,c⟩ := ih (z:=r) (by omega) g.1 a0
    exact ⟨x,t+e,compose g l (by omega),by rw [Nat.succ_mul];omega⟩

theorem width_guard (b0 : 2^80≤b) (j : ℕ) : 5*width b j≤3*base b j := by
  unfold width base
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have := (explicitSeedFloor_bounds b i).1
  have q := (rootCoreWidth_guard (b:=explicitSeedFloor b i) (by omega)).2
  unfold ndGeom2ShiftedWideSymmetricWidth at q
  omega

theorem base_succ (b j : ℕ) : base b (j+1)=base b j+explicitSeedFloor b j := sum_range_succ _ _

theorem base_growth (b : ℕ) (g : 0<j) : base b (j+1) ≤ 3*base b j := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  rw [base_succ,base_succ,explicitSeedFloor]
  omega

theorem base_mono (b : ℕ) : Monotone (base b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [base_succ];omega

theorem cap_eq (cap : ℕ → ℕ) (j : ℕ) : ndRootCoreCapSum cap j = ∑ i∈range j,cap i := by
  induction j generalizing cap with
  | zero => simp [ndRootCoreCapSum]
  | succ k ih => rw [ndRootCoreCapSum,ih,sum_range_succ',add_comm];rfl

theorem cost_mono (b q P : ℕ) : Monotone (cost b q P) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold cost width
  rw [cap_eq,cap_eq,sum_range_succ,sum_range_succ caps]
  omega

theorem choose {J : ℕ} (w : A<base b J) (l : 2*base b (n+1)≤A) :
    ∃ j,n<j ∧ j<J ∧ 2*base b j≤A ∧ A<6*base b j := by
  let S := (range J).filter (fun j => 2*base b j≤A)
  have h : n+1<J := by
    by_contra! c
    have := base_mono b c
    omega
  have s : S.Nonempty := ⟨n+1,mem_filter.mpr ⟨mem_range.mpr h,l⟩⟩
  let j := S.max' s
  have y := mem_filter.mp (S.max'_mem s)
  have g : n+1≤j := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr h,l⟩)
  have p : j<J := mem_range.mp y.1
  refine ⟨j,g,p,y.2,?_⟩
  have v : A<2*base b (j+1) := by
    by_contra! m
    have b' : j+1<J := by
      by_contra! c
      have := base_mono b c;omega
    have x : j+1≤j := le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr b',m⟩)
    omega
  have := base_growth (j:=j) b (by omega)
  omega
#print axioms short
#print axioms choose
#print axioms cost_mono
end
end StripCentralJoin
