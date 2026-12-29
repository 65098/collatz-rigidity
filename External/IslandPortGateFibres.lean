-- Lean 4.30.0-rc2. The lower destinations have only a quadratic loss over their full range.
import IslandPortGateSecond
namespace IslandPortGateFibres
open ForestGateFamily IslandPortGateNormal IslandPortGateDest IslandPortGateOrdinary
open IslandPortGateSecond StripGateClock StripLandingCell FloorVisits Filter Finset Classical
open OddCharge CrossScale Clock24
noncomputable section
def labels (n : ℕ) := (clean n).image (dest n)
def width (n : ℕ) := lower n-gap (height n)
theorem size : ∀ᶠ n in atTop, (clean n).card ≤
    (labels n).card*((6*height n+1)*2)*2^(height n-width n) := by
  filter_upwards [lands,depthLarge.eventually large,eventually_ge_atTop 20] with n v h a
  have u := shape a
  have b : depth n+1=height n := Nat.sub_add_cancel (by omega)
  have g : gap (height n)≤gap (depth n)+1 := by
    change (6*height n).log2 < gap (depth n)+1
    apply (Nat.log2_lt (by omega : 6*height n≠0)).mpr
    change 6*height n<2^((6*depth n).log2+1+1)
    rw [pow_succ]
    have := Nat.lt_log2_self (n:=6*depth n)
    omega
  have w : 1≤width n := by unfold width lower;omega
  have e : width n≤depth n+1 := by unfold width lower;omega
  let F := fun z q t => (clean n).filter (node (depth n) (width n) z q t)
  have cap (z q t) : (F z q t).card ≤ 2^(height n-width n) := by
    let D := height n-width n
    have sep {x y} (l : x∈F z q t) (r : y∈F z q t) (p : x<y)
        (m : x%2^D=y%2^D) : False := by
      have s := close (mem_filter.mp l).2 (mem_filter.mp r).2 e
      rw [b] at s
      exact s.not_ge (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' p.le).mp m))
    rw [← card_range (2^(height n-width n))]
    apply card_le_card_of_injOn (fun x => x%2^D)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro x l y r m
    rcases lt_trichotomy x y with p|p|p
    · exact (sep l r p m).elim
    · exact p
    exact (sep r l p m.symm).elim
  let U := labels n ×ˢ range (6*height n+1) ×ˢ ({1,2} : Finset ℕ)
  let A := fun p : ℕ × ℕ × ℕ => F p.1 p.2.1 (slot (depth n) p.1 p.2.1 p.2.2)
  have sub : clean n ⊆ U.biUnion A := by
    intro x m
    obtain ⟨_,l,r,t,i,p⟩ := v x m
    have o : node (depth n) (width n) (dest n x) (odds x t) t x := by
      refine ⟨l,by rwa [b],p.1,rfl,?_⟩
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (gap (height n)))
      rw [← mul_assoc,← pow_add,show gap (height n)+width n=lower n by unfold width lower;omega]
      have z := MobileOctaves.pay p 1
      rw [mul_one] at z
      exact z.trans (Nat.mul_le_mul_right _
        ((MobileTail.flat (2^lower n) x t).trans (i.trans (Nat.lt_log2_self (n:=6*height n)).le)))
    have q : ∃ a∈({1,2}:Finset ℕ),slot (depth n) (dest n x) (odds x t) a=t := by
      rcases clocks o w with z|z
      · exact ⟨1,by simp,z⟩
      exact ⟨2,by simp,z⟩
    obtain ⟨k,k0,s⟩ := q
    refine mem_biUnion.mpr ⟨(dest n x,odds x t,k),mem_product.mpr
      ⟨mem_image_of_mem _ m,mem_product.mpr ⟨mem_range.mpr
        ((ForestGateFiber.oddCount _ _).trans_lt (Nat.lt_succ_of_le i)),k0⟩⟩,?_⟩
    change x∈F _ _ (slot (depth n) (dest n x) (odds x t) k)
    rw [s];exact mem_filter.mpr ⟨m,o⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ (fun p _ => cap p.1 p.2.1 (slot (depth n) p.1 p.2.1 p.2.2))).trans_eq
  simp [U,smul_eq_mul]
#print axioms size
end
end IslandPortGateFibres
