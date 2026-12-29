-- Lean 4.30.0-rc2. Cost of each common intermediate height, including short gaps.
import IslandPortRatioMulti
namespace IslandPortRatioSavings
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels IslandPortRatioMulti
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal StripGateClock
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H h G : ℕ}
def gain (n d : ℕ) := min d (gap ((n+2)^6)-3)
theorem price (n H h : ℕ) : fee n H h*2^gain n (H-h)≤2^(H-h) := by
  let d := H-h
  let s := gain n d
  have ds : s≤d := min_le_left _ _
  have m0 : 3≤gap ((n+2)^6) := by
      unfold gap
      have e : 2^2≤6*(n+2)^6 := by
        have q : 0<(n+2)^6 := by positivity
        omega
      have r := (Nat.le_log2 (by omega : 6*(n+2)^6≠0)).mpr e
      omega
  have u : s≤gap ((n+2)^6)-3 := min_le_right _ _
  all_goals
    have m : 3+s≤gap ((n+2)^6) := by omega
    have r : 16*2^d+2 < 2^(d-s)*radix n := by
      unfold radix
      rw [← pow_add]
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2)
        (show d+5≤d-s+(gap ((n+2)^6)+2) by omega))
      rw [pow_add]
      have := Nat.two_pow_pos d
      omega
    have q := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr r
    apply le_trans (Nat.mul_le_mul_right (2^s) (Nat.succ_le_of_lt q))
    rw [← pow_add,Nat.sub_add_cancel ds]

inductive Stack (P : ℕ → Port n) (V : Finset ℕ) (K : ℕ) : ℕ → ℕ → Prop where
  | endGap {H : ℕ} (a : K≤H) : Stack P V K H (gain n (H-K))
  | more {H h G : ℕ} (a : h≤H) (q : Common P V h) (s : Stack P V K h G) :
      Stack P V K H (gain n (H-h)+G)

theorem budget (s : Stack P V K H G) :
    K≤H ∧ ∃ b, b*2^G≤2^(H-K) ∧ ∀ i T, T⊆V → Schedule P i K T H b := by
  induction s with
  | endGap a => exact ⟨a,_,price _ _ _,fun _ _ _ => .last⟩
  | @more H h G a q _ ih =>
    obtain ⟨r,b,p,u⟩ := ih
    refine ⟨r.trans a,fee n H h*b,?_,?_⟩
    · rw [pow_add,mul_mul_mul_comm]
      apply le_trans (Nat.mul_le_mul (price _ _ _) p)
      rw [← pow_add,show H-h+(h-K)=H-K by omega]
    intro i T m
    obtain ⟨f,t⟩ := IslandPortRatioMulti.split q i
    exact .step f (t T m) (fun _ _ => u i _ ((filter_subset _ _).trans m))
#print axioms budget
end
end IslandPortRatioSavings
