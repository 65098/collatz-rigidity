-- Lean 4.30.0-rc2. Exact optimizer for pair-dependent clock propagation.
import IslandPortRatioRich
namespace IslandPortRatioTicks
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioHalve IslandPortRatioSavings
open GuardLinkFan GuardDualTable Finset Classical StripGateClock StripTriStamp
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H h G : ℕ}
def ticks (P : ℕ → Port n) (V : Finset ℕ) (K H : ℕ) :=
  (Ico K H).filter fun t => Free P V (t+1) t

theorem exactFit {j : ℕ} (_a : j<H) :
    fits n H j ↔ H-j+3≤gap ((n+2)^6) := by
  let d := H-j
  let g := gap ((n+2)^6)
  change 16*2^d+2<2^(g+2) ↔ d+3≤g
  constructor
  · intro u
    by_contra e
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show g+2≤d+4 by omega)
    rw [pow_add 2 d] at p
    omega
  intro u
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show d+5≤g+2 by omega)
  rw [pow_add 2 d] at p
  have := Nat.two_pow_pos d
  omega

theorem upper (s : Route P V K H G) : G≤(ticks P V K H).card := by
  induction s with
  | stop => exact Nat.zero_le _
  | @pay H G _ ih =>
    exact ih.trans (card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega))))
  | @skip H h G l f s ih =>
    have e : Disjoint (Ico h H) (ticks P V K h) := by
      apply disjoint_left.mpr
      intro x a b
      have := (mem_Ico.mp a).1
      have := (mem_Ico.mp (mem_filter.mp b).1).2
      omega
    have c : Ico h H ∪ ticks P V K h ⊆ ticks P V K H := by
      intro x m
      rcases mem_union.mp m with t|t
      · obtain ⟨u,o⟩ := mem_Ico.mp t
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(lower s).trans u,o⟩,?_⟩
        intro v i w q b
        obtain ⟨j,r,z,y⟩ := f v i w q b
        have d := (exactFit (show j<H by omega)).mp z
        exact ⟨j,by omega,(exactFit (by omega)).mpr (by omega),y⟩
      exact filter_subset_filter _ (Ico_subset_Ico_right l) t
    have m := card_le_card c
    rw [card_union_of_disjoint e,Nat.card_Ico] at m
    omega

theorem best (a : K≤H) : Route P V K H (ticks P V K H).card := by
  induction a with
  | refl => simpa [ticks] using (Route.stop : Route P V K K 0)
  | @step H b ih =>
    have e : Ico K (H+1)=insert H (Ico K H) := by
      apply Finset.ext;intro x;rw [mem_Ico,mem_insert,mem_Ico];change K≤H at b;omega
    have m : H∉ticks P V K H := by simp [ticks]
    by_cases u : Free P V (H+1) H
    · have d : ticks P V K (H+1)=insert H (ticks P V K H) := by
        unfold ticks;rw [e,filter_insert];simp [u]
      rw [d,card_insert_of_notMem m]
      have r := Route.skip (Nat.le_succ H) u ih
      rwa [show H+1-H=1 by omega,add_comm 1] at r
    have d : ticks P V K (H+1)=ticks P V K H := by
      unfold ticks;rw [e,filter_insert];simp [u]
    rw [d];exact .pay ih
#print axioms best
#print axioms upper
end
end IslandPortRatioTicks
