-- Lean 4.30.0-rc2. Avoid actual Near tests by thinning pairwise disjoint output sets.
import GuardLinkFlowPack
import IslandPortRatioFinePack
namespace GuardLinkFlowAvoid
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open IslandPortRatioPalette IslandPortRatioLotMask StripPoolAfter StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n : ℕ}
def big (n : ℕ) := 2^(98*height n/100)
def keep (n : ℕ) := 2^(97*height n/100)
theorem high (a : 2^128≤n) : 10000*(n+100)≤height n := by
  unfold height
  rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
  have z : 1000≤n := by omega
  clear a
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le z
  ring_nf;omega

theorem clear (H : 10000≤height n) {U : Finset ℕ} {x y} (t : x∈U)
    (s : x∈shell n) (v : y∈shell n) (u : y∉halo n U) : Strong n x y := by
  apply StripPoolAfter.lift H U t s v
  intro z e _ q
  exact u (mem_biUnion.mpr ⟨z,e,mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr q.1,q.2⟩⟩)
theorem cost (a : 2^128≤n) {Z : Finset ℕ} (s : Z.card≤keep n + keep n*((n+1)*2)) :
    (insert (2^(height n-1)) (halo n Z)).card < big n := by
  have h := high a
  have b : (n+1)*2≤2^(n+2) := by rw [pow_succ];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have j : Z.card≤2^(97*height n/100+(n+2)+1) := by
    rw [pow_succ,pow_add]
    have := Nat.mul_le_mul_left (keep n) b
    have := Nat.le_mul_of_pos_right (keep n) (Nat.two_pow_pos (n+2))
    unfold keep at *;omega
  have z := (countHalo n Z).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ j))
  unfold StripPoolAfter.factor speed tol g at z
  rw [←pow_add,mul_comm 2 (2^_),←pow_succ,←pow_add] at z
  have t : (halo n Z).card ≤ 2^(98*height n/100-2) :=
    z.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e : big n=2^(98*height n/100-2)*4 := by
    unfold big
    rw [show 4=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  rw [e]
  have := card_insert_le (2^(height n-1)) (halo n Z)
  have := Nat.two_pow_pos (98*height n/100-2)
  omega

theorem pick {N : ℕ} (S : ℕ → Finset ℕ) (F : Finset ℕ) (c : F.card<N)
    (inj : ∀ i<N,∀ j<N,∀ x∈S i,x∈S j → i=j) :
    ∃ i<N,∀ x∈S i,x∉F := by
  by_contra! e
  choose! f h k using e
  have l := card_le_card_of_injOn f (s:=range N) (t:=F)
    (fun i I => k i (mem_range.mp I)) (by
      intro i I j J w
      exact inj i (mem_range.mp I) j (mem_range.mp J) _ (h i (mem_range.mp I)) (w.symm ▸ h j (mem_range.mp J)))
  rw [card_range] at l
  exact c.not_ge l
#print axioms cost
#print axioms pick
end
end GuardLinkFlowAvoid
