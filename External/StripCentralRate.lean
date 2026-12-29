-- Lean 4.30.0-rc2. Independent module.
import StripCentralExact
namespace StripCentralRate
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralJoin StripCentralSeed StripCentralExact
variable {J m P l : ℕ}

theorem double (h : 200≤b) (i : ℕ) :
    2*explicitSeedFloor b i ≤ explicitSeedFloor b (i+200) := by
  let v := explicitSeedFloor b i
  have p (s : ℕ) : v+s*(v/100)≤explicitSeedFloor b (i+s) := by
    induction s with
    | zero => simp [v]
    | succ j ih =>
      rw [Nat.succ_mul,←add_assoc,←Nat.add_assoc i j 1,explicitSeedFloor];omega
  have hl : 200≤v := h.trans (explicitSeedFloor_bounds b i).1
  change 2*v≤_
  have := p 200;omega

theorem horizon (h : 200≤b) (l : ℕ) : 2^l*b ≤ explicitSeedFloor b (200*l) := by
  induction l with
  | zero => simp [explicitSeedFloor]
  | succ l ih =>
    rw [Nat.mul_succ,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (double h _)

theorem fuel (a : A≤2^l) (p : 0<l) : 14^(11*l)*A<15^(11*l) := by
  rw [pow_mul,pow_mul 15]
  apply (Nat.mul_le_mul_left _ a).trans_lt
  rw [←mul_pow]
  exact Nat.pow_lt_pow_left (by decide) p.ne'

theorem index (h : 200≤b) (a : A≤2^l) :
    ∃ J, A<base b J ∧ J≤200*l+1 ∧ base b J≤b+3*A := by
  have u := horizon h l
  have v : A<base b (200*l+1) := by
    rw [base_succ]
    have x := Nat.mul_le_mul_left (2^l) h
    have y := Nat.two_pow_pos l
    omega
  let S := (range (200*l+2)).filter (fun i => A<base b i)
  have w : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega : 200*l+1<200*l+2),v⟩⟩
  let J := S.min' w
  obtain ⟨f,g⟩ := mem_filter.mp (show J∈S from S.min'_mem w)
  have p := mem_range.mp f
  refine ⟨J,g,by omega,?_⟩
  rcases Nat.eq_zero_or_pos J with e|j
  · simp [e,base]
  have k : base b (J-1)≤A := by
    by_contra! t
    have e : J≤J-1 := min'_le S (J-1) (mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩)
    omega
  by_cases q : J=1
  · simp [q,base,explicitSeedFloor]
  have r := base_growth b (j:=J-1) (by omega)
  rw [Nat.sub_add_cancel j] at r;omega

theorem width_bound (j v : ℕ) (a : base b j ≤ 2^(5*v)) :
    width b j≤ j*2^(3*v) := by
  have h (i : ℕ) (I : i∈range j) : ndRootCoreWidth (explicitSeedFloor b i)≤2^(3*v) := by
    have g : explicitSeedFloor b i≤base b j :=
      single_le_sum (f:=fun k => explicitSeedFloor b k) (fun _ _ => Nat.zero_le _) I
    have t : (explicitSeedFloor b i:ℝ)≤(2:ℝ)^(5*v) := by exact_mod_cast (g.trans a)
    apply Nat.ceil_le.mpr
    have c := Real.rpow_le_rpow (Nat.cast_nonneg _) t (by norm_num : (0:ℝ)≤3/5)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at c
    rw [Nat.cast_pow, Nat.cast_ofNat, ←Real.rpow_natCast]
    push_cast at c ⊢
    rw [show 5*(v:ℝ)*(3/5)=3*v by ring] at c
    exact c
  unfold width
  simpa using (sum_le_card_nsmul _ _ _ h)

def budget (b n q P L v : ℕ) :=
  let J := 200*L+1
  2*base b (n+1)*(thin P+2) + 11*L*(4*(J*2^(3*v))+J*(16+J)+2*J+3+fee b q P)

theorem paid (b0 : 200≤b) (r : Available b n q) (p : 0<z) (u : z%3≠0)
    (h : 1≤P) (a : 0<A) (v : ℕ) (l0 : 0<l) (w : A≤2^l) (d : b+3*A≤2^(5*v)) :
    ∃ x t,Rise P z x A t ∧ 2*A≤t+budget b n q P l v ∧ t≤2*A+budget b n q P l v := by
  obtain ⟨j,t,y,g⟩ := index b0 w
  obtain ⟨x,k,W,c,e⟩ := r P A j _ z h a t (fuel w l0) p u
  have g0 := width_bound j v (g.trans d)
  have e0 : ndRootCoreCapSum caps j≤j*(16+j) := by
    rw [cap_eq]
    have e1 (i) (I : i∈range j) : caps i≤16+j := by unfold caps;have := mem_range.mp I;omega
    simpa using (sum_le_card_nsmul _ _ _ e1)
  have m : bill b n q P j (11*l)≤budget b n q P l v := by
    unfold bill budget cost
    dsimp
    have r1 := g0.trans (Nat.mul_le_mul_right (2^(3*v)) y)
    have r2 := e0.trans (Nat.mul_le_mul y (Nat.add_le_add_left y 16))
    gcongr
  exact ⟨x,k,W,by omega,by omega⟩

#print axioms paid
#print axioms width_bound
end
end StripCentralRate
