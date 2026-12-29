import PooledHit
namespace PooledWidth
open Finset Classical Clock24 CrossScale FloorVisits PooledSource PooledHit
noncomputable section
variable {n b H t x y z : ℕ}

theorem same (X : x ∈ origin n H) (Y : y ∈ origin n H)
    (p : Landing (2^b) x z t) (q : Landing (2^b) y z t)
    (u : 4*t ≤ z) : odds x t ≤ odds y t := by
  by_contra! e
  have a := (mem_Ico.mp (mem_filter.mp X).1).1
  have g := (mem_Ico.mp (mem_filter.mp Y).1).2
  have j := (GuardPackSpace.line p rfl).1
  have f := (GuardPackSpace.line q rfl).2
  have L := Competition.oddsBound y t
  have w := Nat.mul_le_mul_left (2^t) (show 4*odds y t ≤ z by omega)
  have c := (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show odds y t+1 ≤ odds x t by omega))).trans j
  rw [pow_succ] at c
  linarith only [c,w,f,Nat.mul_lt_mul_of_pos_left (show y<2*x by omega)
    (by positivity : 0<3^odds y t),Nat.zero_le (3^odds y t*x)]

def fiber (n H b z t : ℕ) := (kept n H b).filter fun x => Landing (2^b) x z t

theorem width (a : 2^40 ≤ n) (B : b ∈ levels n)
    (P : (z,t) ∈ pairs n H b) :
    (fiber n H b z (100*n+t)).card * 2^b ≤ 353*2^(100*n) := by
  obtain ⟨s,S,V⟩ := mem_biUnion.mp P
  obtain ⟨Z,T⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp V).1).1
  have l : 2^(b-1) ≤ z := (mem_Icc.mp (mem_filter.mp Z).1).1
  have j : t < IslandPortRatioRelayFiber.steps (DensityDescent.bits s) := mem_range.mp T
  obtain ⟨g,h⟩ := mem_Icc.mp (mem_filter.mp S).1
  obtain ⟨b1,b2⟩ := mem_Icc.mp B
  have w := LandingLinear.clocks (by omega : 2^40 ≤ s)
  have u : 4*(100*n+t) ≤ z := by
    have huge (k : ℕ) (r : 40 ≤ k) : 1000*(k+1) ≤ 2^k := by
      induction k, r using Nat.le_induction with
      | base => decide
      | succ k r ih => rw [pow_succ];omega
    have := huge (b-1) (by omega)
    omega
  let A := fiber n H b z (100*n+t)
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card * _ ≤ _
    simp [e]
  let x := A.min' v
  let y := A.max' v
  obtain ⟨p,c⟩ := mem_filter.mp (show x ∈ fiber n H b z (100*n+t) from min'_mem A v)
  obtain ⟨q,r⟩ := mem_filter.mp (show y ∈ fiber n H b z (100*n+t) from max'_mem A v)
  obtain ⟨X,C⟩ := mem_filter.mp p
  have Y := (mem_filter.mp q).1
  have eq := le_antisymm (same Y X r c u) (same X Y c r u)
  have w1 : 100*n+t ≤ 620*n := by
    have f : 2^(DensityDescent.bits s) ≤ 2^(2*s+3) := by
      apply (DensityDescent.width s).2.1.trans
      rw [pow_add,pow_mul,mul_comm _ (2^3)]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp f
    unfold IslandPortRatioRelayFiber.steps at j
    omega
  have line1 := LandingBudget.line (K:=88) c w1 (by exact_mod_cast C)
  have line2 := (GuardPackSpace.line r eq).1
  have dist : z*y ≤ z*x + 88*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (100*n+t))
    linarith only [Nat.mul_le_mul_right y line1,Nat.mul_le_mul_right x line2]
  have sub : A ⊆ Icc x y := fun _ p => mem_Icc.mpr ⟨min'_le _ _ p,le_max' _ _ p⟩
  have count := card_le_card sub
  rw [Nat.card_Icc] at count
  have xy : x ≤ y := min'_le _ _ (max'_mem A v)
  have dz : 2^b ≤ 2*z := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at e
    omega
  have sy := (mem_Ico.mp (mem_filter.mp Y).1).2
  have sb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 100*n)
  apply le_trans (Nat.mul_le_mul_right (2^b) (show A.card ≤ y-x+1 by omega))
  have d1 := congrArg (fun j => z*j) (Nat.sub_add_cancel xy)
  dsimp at d1
  linarith only [dist,Nat.mul_le_mul_left (y-x) dz,d1,sb,sy]

theorem row (a : 2^40 ≤ n) (G : heightOK n H) (B : b ∈ levels n) :
    (kept n H b).card * 2^b ≤ (pairs n H b).card * (353 * 2^(100*n)) := by
  let f := fun p : ℕ × ℕ => fiber n H b p.1 (100*n+p.2)
  have sub : kept n H b ⊆ (pairs n H b).biUnion f := by
    intro x X
    obtain ⟨p,P,L⟩ := bridge a G B X
    exact mem_biUnion.mpr ⟨p,P,mem_filter.mpr ⟨X,L⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul,←smul_eq_mul (pairs n H b).card,←sum_const]
  exact sum_le_sum fun _ P => width a B P
#print axioms row
end
end PooledWidth
