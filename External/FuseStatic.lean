import FuseMass
namespace FuseStatic
open Finset Classical GateTest CrossScale HeightGain ResidueBand
open ResidueImage ResidueHarmonic ResidueLoad ResidueClip SyracuseBalance
noncomputable section

variable {n k D C M Q m b s H : ℕ}

theorem swapHeight (d : k*k+k ≤ n) (u : M ≤ k) (S : s ∈ band n k M)
    {r : Z s} {I J : ℕ} (h : ¬Safe J r.val) :
    fiber (clean n k D C (fun _ => I)) b s r ⊆ fiber (clean n k D C (fun _ => J)) b s r := by
  intro z Z
  have e := (exactValue d u S Z).2.1
  obtain ⟨l,o,t⟩ := mem_filter.mp Z
  obtain ⟨v,a⟩ := mem_filter.mp l
  obtain ⟨g,f,_⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨g,f,by rw [e];exact h⟩,a⟩,o,t⟩

theorem equal (d : k*k+k ≤ n) (u : M ≤ k) (S : s ∈ band n k M)
    {r : Z s} (h : ¬Safe H r.val) :
    r ∈ kept (clean n k D C (fun _ => H)) (NearLanding.cuts n k) Q m s ↔
    r ∈ kept (clean n k D C (fun _ => 0)) (NearLanding.cuts n k) Q m s := by
  have e : ¬Safe 0 r.val := fun a => h (monoHeight (Nat.zero_le _) a)
  have v : load (clean n k D C (fun _ => H)) (NearLanding.cuts n k) s r =
      load (clean n k D C (fun _ => 0)) (NearLanding.cuts n k) s r := by
    unfold load
    apply sum_congr rfl
    intro b _
    rw [Subset.antisymm (swapHeight (I:=H) (D:=D) (C:=C) (b:=b) d u S e)
      (swapHeight d u S h)]
  simp only [kept,mem_filter,v]

def sites (n k D C M Q m : ℕ) := pool n k D C (fun _ => 0) M Q m

theorem fixed (d : k*k+k ≤ n) (u : M ≤ k) :
    pool n k D C (fun _ => H) M Q m =
      (sites n k D C M Q m).filter fun y => ¬Safe H y := by
  ext y
  constructor
  · intro a
    obtain ⟨s,S,Z⟩ := mem_biUnion.mp a
    obtain ⟨_,_,b,B,_,h⟩ := interval d u S Z
    obtain ⟨r,R,rfl⟩ := mem_image.mp Z
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨s,S,mem_image.mpr
      ⟨r,(equal d u S h).mp R,rfl⟩⟩,h⟩
  intro a
  obtain ⟨b,h⟩ := mem_filter.mp a
  obtain ⟨s,S,Z⟩ := mem_biUnion.mp b
  obtain ⟨r,R,rfl⟩ := mem_image.mp Z
  exact mem_biUnion.mpr ⟨s,S,mem_image.mpr ⟨r,(equal d u S h).mpr R,rfl⟩⟩

theorem finish (d : k*k+k ≤ n) (u : M ≤ k) (D C Q m : ℕ) :
    ∃ H ≥ 2, ∀ J ≥ H, pool n k D C (fun _ => J) M Q m =
      (sites n k D C M Q m).filter fun y => ¬Converges y := by
  obtain ⟨H,a,g⟩ := FluxHeight.finiteHeight (2^(100*n+1))
  refine ⟨H,a,fun J l => ?_⟩
  rw [fixed d u]
  apply filter_congr
  intro y Y
  obtain ⟨s,S,Z⟩ := mem_biUnion.mp Y
  obtain ⟨_,_,b,B,p,_⟩ := interval d u S Z
  have t := (mem_Icc.mp B).2
  exact not_congr ⟨fun ⟨i,w,_⟩ => ⟨i,w⟩,
    fun e => monoHeight l (g y (p.trans (Nat.pow_le_pow_right (by decide) (by omega))) e)⟩
#print axioms finish
end
end FuseStatic
