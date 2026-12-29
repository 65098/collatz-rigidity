import PooledSource
namespace PooledHit
open Finset Classical Clock24 CrossScale PortResidualMask PooledSource
open DensityDescent IslandPortRatioRelayFiber LandingBudget DensityLanding DensityFast
open FloorVisits PortResidualBand
noncomputable section
variable {n H b x s : ℕ}

def heightOK (n H : ℕ) := ∀ s ∈ bands n, 2^(6*bits s) ≤ H

def kept (n H b : ℕ) := (origin n H).filter fun x => spent x (620*n) b ≤ 88

def pairs (n H b : ℕ) := (bands n).biUnion fun s =>
  (LandingSupport.pairs (100*n) H s b).filter fun p =>
    ∃ y ∈ LandingWidth.kept (100*n) H s b 88, y ∉ blocked (bits s) ∧ Landing (2^b) y p.1 p.2

theorem before (X : x ∈ origin n H) (B : b ∈ levels n) (i : ℕ) (I : i ≤ 100*n) (a : 0 < n) :
    2^b < run x i := by
  obtain ⟨l,v,_⟩ := mem_filter.mp X
  have s := (mem_Icc.mp (mem_filter.mp v).1).1
  have p := (mem_Ico.mp l).1
  have u := ChargeLanding.splitOdds x i (100*n-i)
  rw [Nat.add_sub_of_le I] at u
  have r := Competition.oddsBound (run x i) (100*n-i)
  have t := (mem_Icc.mp B).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  apply lt_of_lt_of_le _ (OddCharge.ordered x i)
  unfold OddCharge.base
  apply lt_of_lt_of_le _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) p)
  rw [←pow_add,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem bridge (a : 2^40 ≤ n) (G : heightOK n H) (B : b ∈ levels n) (X : x ∈ kept n H b) :
    ∃ p ∈ pairs n H b, Landing (2^b) x p.1 (100*n+p.2) := by
  obtain ⟨O,C⟩ := mem_filter.mp X
  obtain ⟨_,S,Y,U⟩ := mem_filter.mp O
  let s := odds x (100*n)
  let y := run x (100*n)
  obtain ⟨l,h⟩ := mem_Icc.mp (mem_filter.mp (show s ∈ bands n from S)).1
  obtain ⟨b1,b2⟩ := mem_Icc.mp B
  have v : 2^40 ≤ s := by omega
  have w : steps (bits s) ≤ 520*n := by
    have j : 2^(bits s) ≤ 2^(2*s+3) := by
      apply (width s).2.1.trans
      rw [pow_add,pow_mul,mul_comm _ (2^3)]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp j
    unfold steps; omega
  have y0 : y ≤ 2^bits s := ((limits Y).2.1.2.trans (width s).1).le
  have y1 : y ∈ fast (100*n) H s := by
    obtain ⟨j,J,R⟩ := descend y0 U
    exact mem_sdiff.mpr ⟨Y,fun g => ((mem_filter.mp g).2 j J).not_ge R⟩
  obtain ⟨t,T,z,Z,L⟩ := landing (b:=b) y1 ((LandingLinear.margin v).trans (by omega))
    (by omega) (G s S)
  have c : spent y (steps (bits s)) b ≤ 88 := by
    have q : spent x (100*n+steps (bits s)) b ≤ spent x (620*n) b :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => nonneg ..)
    unfold spent at q
    rw [sum_range_add] at q
    simp only [shifted] at q
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => nonneg ..)) (q.trans C)
  have k : y ∈ LandingWidth.kept (100*n) H s b 88 := mem_filter.mpr ⟨y1,c⟩
  have m : (z,t) ∈ LandingSupport.pairs (100*n) H s b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Z,mem_range.mpr T⟩,y,k,L⟩
  refine ⟨(z,t),mem_biUnion.mpr ⟨s,S,mem_filter.mpr ⟨m,y,k,U,L⟩⟩,
    (shifted ..).trans L.1,L.2.1,?_⟩
  intro i I
  by_cases j : i ≤ 100*n
  · exact before O B i j (by omega)
  rw [←Nat.add_sub_of_le (le_of_not_ge j),shifted]
  exact L.2.2 (i-100*n) (by dsimp at I;omega)

#print axioms bridge
end
end PooledHit
