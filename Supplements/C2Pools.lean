import FluxHeight
import PooledSites
import SyracuseCriterion
import NearCriterion

namespace C2Pools
open Finset GateTest HeightGain NearLanding NearSites Classical
def All : Prop := ∀ x, 0 < x → Converges x

theorem nearEmpty (a : All) (n k : ℕ) (q : 20*k ≤ 100*n) :
    ∃ H ≥ 2, ∀ b ∈ cuts n k, sites n H k b = ∅ := by
  obtain ⟨H,u,f⟩ := FluxHeight.finiteHeight (2^(100*n))
  refine ⟨H,u,?_⟩
  intro b B
  apply eq_empty_of_forall_notMem
  intro z h
  have y := mem_Icc.mp (mem_filter.mp h).1
  have w := (mem_Icc.mp B).2.trans (Nat.sub_le ..)
  exact miss u q h (f z (y.2.trans (Nat.pow_le_pow_right (by decide) w))
    (a z ((Nat.two_pow_pos _).trans_le y.1)))

theorem near_iff : NearCriterion.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (NearCriterion.sufficient p),?_⟩
  intro C c l
  obtain ⟨H,q,f⟩ := nearEmpty C (l+1) (l+1) (by omega)
  refine ⟨l+1,l+1,by omega,by omega,H,q,?_⟩
  unfold mean
  rw [sum_eq_zero,zero_div,mul_zero]
  · norm_num
  intro b B
  simp [f b B]

theorem syracuse_iff : SyracuseCriterion.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (SyracuseCriterion.sufficient p),?_⟩
  intro C D L
  let k := L+1
  let n := k*k+k
  obtain ⟨H,q,f⟩ := nearEmpty C n k (by unfold n;omega)
  have l : 100*n-k ∈ cuts n k := mem_Icc.mpr ⟨by omega,le_rfl⟩
  exact ⟨n,k,Nat.lt_succ_self L,le_rfl,H,q,_,l,by rw [f _ l,card_empty,mul_zero];positivity⟩

theorem pooledEmpty (a : All) (n : ℕ) :
    ∃ H, PooledHit.heightOK n H ∧
    PooledCriterion.mean n H = 0 ∧ PooledSites.mean n H = 0 := by
  obtain ⟨H,_,safe⟩ := FluxHeight.finiteHeight (2^(48*n))
  obtain ⟨J,g⟩ := PooledSites.available n
  have p (b : ℕ) (v : b ∈ PooledSource.levels n) :
      PooledHit.pairs n (max H J) b = ∅ := by
    have z : DensityLanding.unresolved b (max H J) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y h
      obtain ⟨w,f⟩ := mem_filter.mp h
      have q := mem_Icc.mp w
      have u := (mem_Icc.mp v).2
      exact f (monoHeight (le_max_left ..) (safe y
        (q.2.trans (Nat.pow_le_pow_right (by decide) u)) (a y ((Nat.two_pow_pos _).trans_le q.1))))
    ext x
    simp [PooledHit.pairs,LandingSupport.pairs,z]
  refine ⟨max H J,fun s h => (g s h).trans (le_max_right ..),?_,?_⟩
  · unfold PooledCriterion.mean
    rw [sum_eq_zero,zero_div]
    intro b B
    simp [p b B]
  · unfold PooledSites.mean
    rw [sum_eq_zero,zero_div]
    intro b B
    simp [PooledClock.sites,p b B]

theorem pooled_iff : PooledCriterion.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (PooledCriterion.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,t,_⟩ := pooledEmpty a (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,by rw [t,mul_zero];norm_num⟩

theorem sites_iff : PooledSites.Bound ↔ All := by
  refine ⟨fun p => DensityTargets.criterion.mp (PooledSites.sufficient p),?_⟩
  intro a c L
  obtain ⟨H,g,_,t⟩ := pooledEmpty a (L+1)
  exact ⟨_,Nat.lt_succ_self L,H,g,by rw [t,mul_zero];norm_num⟩

#print axioms nearEmpty
#print axioms near_iff
#print axioms syracuse_iff
#print axioms pooledEmpty
#print axioms pooled_iff
#print axioms sites_iff
end C2Pools
