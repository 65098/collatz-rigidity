-- Lean 4.30.0-rc2. One word prefix simultaneously controls all m(n+1) pairs of outputs.
import IslandPortRatioHiddenList
import GuardLinkWordTight
namespace IslandPortRatioHiddenBox
open IslandPortRatioPoolWord IslandPortRatioHiddenList GuardLinkWordBand GuardLinkPoolPhase
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolBlind StripPoolSample
open Finset Classical GuardDualSlope
noncomputable section
variable {n k : ℕ} {P : Pair n} {x y : ℕ}
def cell (n k y : ℕ) := y%2^height n / 2^(height n-k)
theorem small (n k y : ℕ) (h : k≤height n) : cell n k y<2^k := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←pow_add,Nat.add_sub_of_le h]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem close (e : cell n k (word (atRow P x))=cell n k (word (atRow P y))) :
    baseX P x<baseX P y+2^cut n*2^(height n-k) := by
  have h : GuardPackShape.base n-cut n=height n := by unfold GuardPackShape.base cut height;omega
  unfold cell at e
  rw [←h,←part,←part,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,h] at e
  let d := 2^cut n*2^(height n-k)
  have r : baseX P x/d=baseX P y/d := e
  have m := Nat.mod_add_div (baseX P x) d
  have q := Nat.mod_add_div (baseX P y) d
  rw [r] at m
  have := Nat.mod_lt (baseX P x) (show 0<d by unfold d;positivity)
  change _<baseX P y+d
  omega

theorem side (h : 2^128≤n) (p : real P) (u : x∈rows P) (v : y∈rows P)
    (e : cell n k (word (atRow P x))=cell n k (word (atRow P y))) (j b) :
    value P j b x≤value P j b y+2^(height n-k) := by
  have r : a P j b*2^cut n≤m P j b := by exact_mod_cast GuardLinkWordTight.slope h p j b
  have q := Nat.mul_le_mul_left (a P j b) (Nat.add_le_add_right (close e).le (flag P j b))
  have l : a P j b*(baseX P x+flag P j b)≤
      a P j b*(baseX P y+flag P j b)+m P j b*2^(height n-k) := by
    linarith only [q,Nat.mul_le_mul_right (2^(height n-k)) r]
  have o := Nat.div_le_div_right (c:=m P j b) l
  rw [Nat.add_mul_div_left _ _ (pos P j b)] at o
  rw [formula p u,formula p v];omega

theorem group {T : Finset ℕ} (h : k≤height n) (p : 0<T.card) :
    ∃ U⊆T,T.card≤2^k*U.card ∧ ∀ x∈U,∀ y∈U,cell n k x=cell n k y := by
  let C := fun i => T.filter fun x => cell n k x=i
  obtain ⟨i,t,m⟩ := exists_max_image (range (2^k)) (fun j => (C j).card)
    ⟨0,mem_range.mpr (Nat.two_pow_pos _)⟩
  refine ⟨C i,filter_subset ..,?_,fun _ u _ v => (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm⟩
  have q : T⊆(range (2^k)).biUnion C := fun y t =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (small _ _ _ h),mem_filter.mpr ⟨t,rfl⟩⟩
  apply (card_le_card q).trans
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul,card_range] using sum_le_card_nsmul (range (2^k))
    (fun j => (C j).card) (C i).card m
#print axioms side
#print axioms group
end
end IslandPortRatioHiddenBox
