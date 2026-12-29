-- Lean 4.30.0-rc2. Maximum coverage is bounded by one ordered pair of actual clocks.
import IslandPortRatioTicks
namespace IslandPortRatioWindows
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioHalve IslandPortRatioTicks
open GuardLinkFan GuardDualTable Finset Classical StripGateClock
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H h G v w : ℕ}
def width (n : ℕ) := gap ((n+2)^6)-3
def windows (S : Finset ℕ) (n : ℕ) := S.biUnion fun j => Ico j (j+width n)
def links (A B : Port n) (K H : ℕ) :=
  ((univ.image (A.D A.i).h).filter fun j =>
    j<H ∧ K<j+width n ∧ Nonempty (Link A B j))
theorem test {t : ℕ} :
    t∈ticks P V K H ↔ K≤t ∧ t<H ∧
      ∀ v∈V,∀ w∈V,v≠w → t∈windows (links (P v) (P w) K H) n := by
  rw [ticks,mem_filter,mem_Ico,and_assoc]
  refine ⟨fun ⟨u,o,m⟩ => ⟨u,o,?_⟩,fun ⟨u,o,m⟩ => ⟨u,o,?_⟩⟩
  · intro v a w b x
    obtain ⟨j,e,f,⟨L⟩⟩ := m v a w b x
    have d := (exactFit (show j<t+1 by omega)).mp f
    have p : t<j+width n := by unfold width;omega
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_image.mpr ⟨L.j,mem_univ _,L.atH⟩,
      by omega,by omega,⟨L⟩⟩,mem_Ico.mpr ⟨e,p⟩⟩
  intro v a w b x
  obtain ⟨j,r,l⟩ := mem_biUnion.mp (m v a w b x)
  obtain ⟨e,f⟩ := mem_Ico.mp l
  unfold width at f
  exact ⟨j,e,(exactFit (by omega)).mpr (by omega),(mem_filter.mp r).2.2.2⟩
theorem windowSize (S : Finset ℕ) (n : ℕ) :
    (windows S n).card≤S.card*width n := by
  apply card_biUnion_le.trans
  simp [Nat.card_Ico]
theorem pair (a : v∈V) (b : w∈V) (x : v≠w) :
    (ticks P V K H).card ≤ (links (P v) (P w) K H).card*width n := by
  apply le_trans _ (windowSize _ _)
  exact card_le_card fun _ t => (test.mp t).2.2 v a w b x
theorem cap (a : v∈V) (b : w∈V) (x : v≠w) (s : Route P V K H G) :
    G≤(n+1)*width n := by
  apply (upper s).trans
  apply (pair (P:=P) a b x).trans
  apply Nat.mul_le_mul_right
  unfold links
  apply (card_filter_le ..).trans
  apply card_image_le.trans
  simp
#print axioms test
#print axioms cap
end
end IslandPortRatioWindows
