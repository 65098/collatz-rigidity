import PooledCriterion

namespace PooledClock
open Finset Classical Clock24 CrossScale FloorVisits PooledSource PooledHit
open DensityDescent LandingDeviation IslandPortRatioRelayFiber GuardClockTail PortResidualMask
noncomputable section
variable {n H b z v t u : ℕ}

def width (n : ℕ) := Nat.sqrt (200*n.log2*n) + (bands n).sup error
def span (n : ℕ) := 10*width n+50

theorem stamp (a : 2^40 ≤ n) (B : b ∈ levels n) (p : (z,t) ∈ pairs n H b) :
    ∃ j : ℕ, 3^j ≤ 2^t*z ∧ 2^t*z ≤ 6*3^j ∧
      2*j ≤ 100*n+t+width n ∧ 100*n+t ≤ 2*j+width n ∧ 2^(b-1) ≤ z ∧ z ≤ 2^b := by
  obtain ⟨s,S,V⟩ := mem_biUnion.mp p
  obtain ⟨M,y,Y,E,L⟩ := mem_filter.mp V
  obtain ⟨Z,T⟩ := mem_product.mp (mem_filter.mp M).1
  have low : 2^(b-1) ≤ z := (mem_Icc.mp (mem_filter.mp Z).1).1
  have r : t < steps (bits s) := mem_range.mp T
  obtain ⟨g,h⟩ := mem_Icc.mp (mem_filter.mp S).1
  obtain ⟨p1,p2⟩ := mem_Icc.mp B
  have v : 2^40 ≤ s := by omega
  have j := LandingLinear.wide v (by omega : s/2 ≤ b)
  have A := (PortResidualBand.limits (mem_sdiff.mp (mem_filter.mp Y).1).1).2.1
  have l : Landing (2^b) y z t := L
  have D := clock v (by omega : s/2 ≤ b) (by omega : b ≤ s)
    (A.2.trans (DensityDescent.width s).1).le E l (by unfold steps at r;omega)
  have w := (mem_filter.mp S).2
  unfold CentralSupport.cost at w
  have f : CentralSupport.delta (100*n) s ≤ Nat.sqrt (200*n.log2*n) :=
    Nat.le_sqrt.mpr (by convert w using 1;ring)
  unfold CentralSupport.delta at f
  have k : error s ≤ (bands n).sup error := le_sup (f:=error) S
  obtain ⟨m,o⟩ := abs_le.mp D
  unfold dev at m o
  have d1 : 2*odds y t ≤ t+error s := by
    exact_mod_cast (show 2*(odds y t:ℝ) ≤ t+(error s:ℝ) by linarith only [o])
  have d2 : t ≤ 2*odds y t+error s := by
    exact_mod_cast (show (t:ℝ) ≤ 2*(odds y t:ℝ)+(error s:ℝ) by linarith only [m])
  obtain ⟨q1,q2⟩ := GuardPackSpace.line l rfl
  refine ⟨odds y t+s,?_,?_,by unfold width;omega,by unfold width;omega,low,l.2.1⟩
  · rw [pow_add]
    exact (Nat.mul_le_mul_left _ A.1).trans q1
  have oo := Competition.oddsBound y t
  have u := Nat.mul_le_mul_left (2^t) (show 2*odds y t ≤ z by omega)
  have i := Nat.mul_le_mul_left (3^odds y t) A.2.le
  rw [pow_succ] at i
  rw [pow_add]
  linarith only [u,i,q2]

theorem near (a : 2^40 ≤ n) (B : b ∈ levels n)
    (p : (z,t) ∈ pairs n H b) (q : (v,u) ∈ pairs n H b) :
    t < u+span n := by
  obtain ⟨j,_,r,f,_,l,_⟩ := stamp a B p
  obtain ⟨i,w,_,_,g,_,h⟩ := stamp a B q
  have d : v ≤ 2*z := by
    have m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at m
    omega
  have e : 2^t * 3^i ≤ 12 * 2^u * 3^j := by
    have m := w.trans (Nat.mul_le_mul_left _ d)
    linarith only [Nat.mul_le_mul_left (2^t) m,Nat.mul_le_mul_left (2*2^u) r]
  by_contra! x
  unfold span at x
  let m := (t-u-4)/5
  have y : j ≤ i+3*m := by unfold m;omega
  have z1 : u+4+5*m ≤ t := by unfold m;omega
  have k : 3^(3*m) ≤ 2^(5*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have L := Nat.pow_le_pow_right (by decide : 0 < 2) z1
  have R := Nat.pow_le_pow_right (by decide : 0 < 3) y
  rw [pow_add,pow_add] at L
  rw [pow_add] at R
  have M := R.trans (Nat.mul_le_mul_left _ k)
  linarith only [e,Nat.mul_le_mul_right (3^i) L,
    Nat.mul_le_mul_left (12*2^u) M,show 0 < 2^u * 3^i * 2^(5*m) by positivity]

def sites (n H b : ℕ) := (pairs n H b).image Prod.fst
theorem price (a : 2^40 ≤ n) (B : b ∈ levels n) :
    (pairs n H b).card ≤ (sites n H b).card * span n := by
  let A := pairs n H b
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ _
    simp [e]
  obtain ⟨⟨z,t⟩,p,m⟩ := exists_min_image A Prod.snd v
  have sub : A ⊆ sites n H b ×ˢ Ico t (t+span n) := by
    rintro ⟨x,u⟩ U
    exact mem_product.mpr ⟨mem_image_of_mem _ U,mem_Ico.mpr ⟨m _ U,near a B U p⟩⟩
  exact (card_le_card sub).trans (by simp)
#print axioms price
end
end PooledClock
