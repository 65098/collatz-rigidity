-- Lean 4.30.0-rc2. A prescribed positive fraction of all arms simultaneously.
import IslandPortRatioAbsoluteFour
namespace IslandPortRatioAbsoluteMany
open ForestPoolPairs GuardLinkJumpBox GuardLinkPoolPhase IslandPortRatioPoolWord
open IslandPortRatioPalette ForestGateFamily IslandPortRatioAbsolute Finset Classical
open IslandPortRatioAbsoluteBins
noncomputable section
variable {n : ℕ} {P : Pair n}
set_option maxRecDepth 4000 in
theorem room (a : 2^128≤n) (b : ℕ) (s : 10000*b≤n) :
    cost n*b+(86*height n/100+8*(n+1)+1)≤87*height n/100 := by
  have d : 10000*(cost n*b+8*(n+1)+4)≤height n*80 := by
    have t := Nat.mul_le_mul_left (cost n) s
    have u : cost n*n+10000*(8*(n+1)+4)≤height n*80 := by
      have q : 1000000≤n := by omega
      have e := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
      have z : cost n*n+10000*(8*(n+1)+4)+80≤(n+1)^6*8 := by
        unfold cost loss
        rw [add_mul,add_mul]
        have r := congrArg (fun x => x*n) (Nat.sub_add_cancel e)
        dsimp only at r
        rw [add_mul] at r
        have m : (n+2)^6*n +4*n+(n+1)*2*n+10000*(8*(n+1)+4)+80≤(n+1)^6*8+(n+1)^6*n := by
          clear a t s r
          obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le q
          ring_nf;omega
        linarith only [m,r]
      unfold height
      have h : (n+1)^6≤((n+1)^6/10)*10+9 := by omega
      linarith only [h,z]
    linarith
  omega
theorem many (a0 : 2^128≤n) (p : real P) (S : Finset (Arm n))
    {W : Finset ℕ} (r : ℕ → ℕ) (s : ∀ x∈W,r x∈rows P)
    {K : ℕ} (h : 2^(cost n*S.card)*K<W.card) :
    ∃ U⊆W,K<U.card ∧ ∀ i∈S,∀ x∈U,∀ y∈U,∀ j : Arm n,
      |val P i j (r x)-val P i j (r y)|<GuardLinkQuietDen.den P i j := by
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨W,Subset.refl _,by simpa using h,by simp⟩
  | @insert i S e ih =>
    rw [card_insert_of_notMem e,Nat.mul_succ,pow_add,mul_comm (2^(cost n*S.card)),mul_assoc] at h
    obtain ⟨U,u,t,b⟩ := thin a0 p i r s h
    obtain ⟨V,v,l,d⟩ := ih (W:=U) (fun x X => s x (u X)) t
    refine ⟨V,v.trans u,l,?_⟩
    intro j J
    rcases mem_insert.mp J with rfl|m
    · exact fun x X y Y => b x (v X) y (v Y)
    exact d j m
#print axioms room
#print axioms many
end
end IslandPortRatioAbsoluteMany
