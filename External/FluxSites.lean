import FluxPeak
import FloorRoot
namespace FluxSites
open Finset Classical CrossScale Clock24 NearLanding NearSites LandingFlux FluxTrim
open FluxClock FluxPeak
noncomputable section
variable {n k H b D C s z : ℕ}

def levels (n k H b D C z : ℕ) :=
  (range (20*k+1)).filter fun s => z ∈ busy n k H b D (radius C D k) s
def selected (n k H b D C : ℕ) := (sites n H k b).filter fun z =>
  20*k+1 ≤ 4*C*(levels n k H b D C z).card

theorem sub (n k H b D C : ℕ) : selected n k H b D C ⊆ sites n H k b := filter_subset ..

theorem countEq (n k H b D C : ℕ) :
    FluxPeak.count n k H b D (radius C D k) =
    ∑ z ∈ sites n H k b, (levels n k H b D C z).card := by
  let R := radius C D k
  have e (s) : (busy n k H b D R s).card =
      ∑ z ∈ sites n H k b, if z ∈ busy n k H b D R s then (1:ℕ) else 0 := by
    rw [sum_boole]
    congr 1
    ext z
    simp [busy,mid]
    tauto
  unfold FluxPeak.count
  change (∑ s ∈ range (20*k+1), (busy n k H b D R s).card) = _
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_boole]
  rfl

theorem dense (h : (20*k+1)*2^b ≤ 2*C*FluxPeak.count n k H b D (radius C D k)) :
    2^b ≤ 4*C*(selected n k H b D C).card := by
  let S := sites n H k b
  let U := selected n k H b D C
  let f := fun z => (levels n k H b D C z).card
  have a (z) (Z : z ∈ S) : 4*C*f z ≤ (20*k+1) +
      (if z ∈ U then 4*C*(20*k+1) else 0) := by
    split
    · have u : f z ≤ 20*k+1 := (card_filter_le ..).trans (card_range _).le
      exact (Nat.mul_le_mul_left _ u).trans (Nat.le_add_left ..)
    rename_i v
    have e : 4*C*f z < 20*k+1 := lt_of_not_ge fun w => v (mem_filter.mpr ⟨Z,w⟩)
    omega
  have y := sum_le_sum a
  have u : (S.filter fun z => z ∈ U) = U := by
    ext z
    exact ⟨fun p => (mem_filter.mp p).2,fun p => mem_filter.mpr ⟨sub _ _ _ _ _ _ p,p⟩⟩
  rw [←mul_sum,sum_add_distrib,←sum_filter,u,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at y
  have v : S.card ≤ 2^b := by
    apply (card_filter_le ..).trans
    rw [Nat.card_Icc]
    have := Nat.two_pow_pos (b-1)
    have := Nat.two_pow_pos b
    omega
  rw [countEq] at h
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 20*k+1)
  change _ ≤ _*(4*C*U.card)
  linarith only [h,y,Nat.mul_le_mul_right (20*k+1) v]

theorem witness (d : 42*k ≤ 100*n) (B : b ∈ cuts n k)
    (L : s ∈ levels n k H b D C z) :
    k ≤ 8*s ∧ ∃ j ∈ shifts k, ∃ t ∈ span s (radius C D k),
      k/2 ≤ gap n b j ∧
      2^(gap n b j) ≤ 2*D*(2*radius C D k+1)*(slab n k H b s z (radius C D k) j t).card := by
  obtain ⟨_,P⟩ := mem_filter.mp L
  obtain ⟨_,⟨j,t⟩,a,h⟩ := mem_filter.mp P
  obtain ⟨u,x,X⟩ := mem_filter.mp a
  obtain ⟨J,T⟩ := mem_product.mp u
  have e := mem_range.mp J
  have y := (mem_Icc.mp B).2
  have r := (mem_filter.mp (mem_filter.mp X).1).2.2.2.1
  exact ⟨r,j,J,t,T,by unfold gap;omega,h⟩

theorem unit (p : 0 < k) (Z : z ∈ selected n k H b D C) : z%3 ≠ 0 := by
  have y := (mem_filter.mp Z).2
  have f : 0 < (levels n k H b D C z).card := by
    by_contra! h
    rw [show (levels n k H b D C z).card = 0 by omega,mul_zero] at y
    omega
  obtain ⟨s,S⟩ := card_pos.mp f
  obtain ⟨_,P⟩ := mem_filter.mp S
  obtain ⟨_,⟨j,t⟩,a,_⟩ := mem_filter.mp P
  obtain ⟨_,x,X⟩ := mem_filter.mp a
  obtain ⟨r,_,_,l,e⟩ := mem_filter.mp X
  have v := (mem_filter.mp r).2.2.2.1
  rw [←l.1]
  exact FloorRoot.unitAfter (by omega)
#print axioms dense
#print axioms witness
#print axioms unit
end
end FluxSites
