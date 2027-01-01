import FluxHeight
import OddVisitLocal

namespace C2Equivalence
open Classical Finset GateTest HeightGain LandingTotal LandingSupport PortResidualSum
open DensityLanding OddVisitLanding OddVisitHeavy

def All : Prop := ∀ x, 0 < x → Converges x

theorem vanishes (a : All) (c n : ℕ) :
    ∃ H, HeightOK c n H ∧ ∀ s ∈ bands c n, ∀ d, mean d H s = 0 := by
  obtain ⟨H,_,safe⟩ := FluxHeight.finiteHeight (2^(2*(n*n)))
  obtain ⟨J,u⟩ := available c n
  refine ⟨max H J,fun s h => (u s h).trans (le_max_right ..),?_⟩
  intro s h d
  have hs : s ≤ 2*(n*n) := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have e (b : ℕ) (l : b ∈ levels s) : unresolved b (max H J) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z m
    obtain ⟨v,f⟩ := mem_filter.mp m
    obtain ⟨q,r⟩ := mem_Icc.mp v
    have w := (mem_Icc.mp l).2.trans hs
    exact f (monoHeight (le_max_left ..) (safe z
      (r.trans (Nat.pow_le_pow_right (by decide) w)) (a z ((Nat.two_pow_pos _).trans_le q))))
  unfold mean
  rw [sum_eq_zero,zero_div]
  intro b l
  simp [pairs,e b l]

theorem simultaneous (a : All) (c n : ℕ) :
    ∃ H, HeightOK c n H ∧ total c n H = 0 ∧
      LandingRefined.sumCost c n H ≤ 0 ∧ large c n H = ∅ := by
  obtain ⟨H,g,z⟩ := vanishes a c n
  have t : total c n H = 0 := sum_eq_zero fun s h => z s h _
  refine ⟨H,g,t,(LandingRefined.compare c n H).trans t.le,?_⟩
  apply eq_empty_of_forall_notMem
  intro s h
  obtain ⟨m,k⟩ := mem_filter.mp h
  have l : LandingRefined.cost (depth c n s) H s ≤ 0 :=
    (min_le_left _ _).trans (z s m _).le
  exact (by norm_num : ¬(1:ℝ) ≤ 0)
    (k.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) l))

theorem total_iff : LandingTotal.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (LandingTotal.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,t,_⟩ := simultaneous a c (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,by rw [t,mul_zero]; positivity⟩

theorem refined_iff : LandingRefined.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (LandingRefined.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,_,t,_⟩ := simultaneous a c (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) t).trans (by positivity)⟩

theorem landing_iff : OddVisitLanding.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (OddVisitLanding.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,_,_,t⟩ := simultaneous a c (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,by simp [t]⟩

theorem local_iff : OddVisitLocal.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (OddVisitLocal.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,_,_,t⟩ := simultaneous a c (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,by simp [t]⟩

#print axioms vanishes
#print axioms simultaneous
#print axioms total_iff
#print axioms refined_iff
#print axioms landing_iff
#print axioms local_iff
end C2Equivalence
namespace C2Equivalence
open Finset OddVisitHeavy OddVisitLanding
theorem heavy_iff :
    (∀ c L : ℕ, ∃ n > L, ∃ H, 16*c*(heavy c n H).card ≤ n*n) ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (OddVisitHeavy.sufficient p),?_⟩
  intro a c L
  let n := L+1+2^40+4+2*c+216*E c
  obtain ⟨H,g,_,_,t⟩ := simultaneous a c n
  have q := included (c:=c) (n:=n) (by unfold n;omega) g
  rw [t] at q
  have z := card_le_card q
  rw [card_empty] at z
  exact ⟨n,by unfold n;omega,H,by rw [Nat.eq_zero_of_le_zero z,mul_zero];omega⟩
#print axioms heavy_iff
end C2Equivalence
