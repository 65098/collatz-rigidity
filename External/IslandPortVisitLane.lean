-- Lean 4.30.0-rc2. Every retained late return has many earlier returns to its very same lane.
import IslandPortVisitBand
namespace IslandPortVisitLane
open IslandPortVisitBand IslandPortVisitBill IslandPortVisitCut IslandPortEarliestFee
open GuardSourceTower IslandPortThin IslandPortLateFee ForestFast ForestWindow Classical
open Filter GateTest GuardBloomBands IslandPortSubgrid IslandPortOnline
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (T : ℕ → ℕ)
def far := long T (fast K)
def near := rest (removed K) T
def cut (j : ℕ) := removed K j ∪ (cleared (far K T) j ∪ cleared (near K T) j)
def keep (j : ℕ) := DepthPool.pool j \ cut K T j

theorem paid : Summable (mass (cut K T)) :=
  ForestWindowGrid.unionPaid (ForestFast.paid K) (ForestWindowGrid.unionPaid
    (IslandPortVisitBand.paid _ (fun _ => (Finset.filter_subset _ _).trans Finset.sdiff_subset))
    (IslandPortVisitBand.paid _ (ForestWindowGrid.sub _ _)))

theorem before {j y : ℕ} (p : y∈rest (cut K T) T j) :
    rank (IslandPortVisitCut.index j) ≤ (history (near K T) j y).card := by
  obtain ⟨m,b⟩ := Finset.mem_sdiff.mp p
  simp only [cut,Finset.mem_union,not_or] at b
  exact many _ (Finset.mem_sdiff.mpr ⟨m,b.1⟩) b.2.2

theorem after (a : Monotone T) {h x j y : ℕ} (l : h≤j)
    (r : x∈low base 0 h) (p : y∈lane T (keep K T) h x j) :
    rank (IslandPortVisitCut.index j) ≤ (history (far K T) j y).card ∧
    ∀ t∈history (far K T) j y, h≤t ∧ t<j ∧ t∈block (IslandPortVisitCut.index j) ∧
      y%2^(t+1)∈lane T (fast K) h x t ∧ code t (y%2^(t+1))=code j y := by
  obtain ⟨u,b,e⟩ := Finset.mem_filter.mp p
  obtain ⟨v,n⟩ := Finset.mem_sdiff.mp u
  simp only [cut,Finset.mem_union,not_or] at n
  obtain ⟨q,g⟩ := Finset.mem_filter.mp r
  have s : y∈far K T j := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨v,n.1⟩,h,l,b,by rwa [e]⟩
  refine ⟨many _ s n.2.1,fun t d => ?_⟩
  obtain ⟨w,z,f,c⟩ := past _ d
  obtain ⟨m,i,k,o,u⟩ := Finset.mem_filter.mp f
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.succ_le_succ k))] at u
  have hi : h ≤ i := by
    by_contra! lt
    have mem : i∈visits base h x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,by
      rw [← e,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : i+1≤h+1))];exact u⟩
    exact (Finset.card_pos.mpr ⟨_,mem⟩).not_ge g
  exact ⟨hi.trans k,w,z,Finset.mem_filter.mpr ⟨m,(a hi).trans o,
    by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : h+1≤t+1)),e]⟩,c⟩

def late (R : ℝ) := ∀ i x H, x∈low base 0 i →
    amount (lane T (keep K T)) i x H ≤ R*StripStopping.fee i x
theorem control (a : Monotone T) {R : ℝ} (c : 0≤R) (v : late K T R) :
    Summable (mass (long T base)) := by
  have s := ForestLane.paid (S:=keep K T) a c v
  apply Summable.of_nonneg_of_le (fun j => by unfold mass;positivity) _ ((paid K T).add s)
  intro j
  have t : long T base j ⊆ cut K T j ∪ long T (keep K T) j := by
    intro y e
    obtain ⟨p,b⟩ := Finset.mem_filter.mp e
    apply Finset.mem_union.mpr
    by_cases l : y∈cut K T j
    · exact .inl l
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp p).1,l⟩,b⟩)
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card t).trans (Finset.card_union_le _ _))) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (a : Monotone T) :
    (∀ R : ℝ, ∃ i x H, x∈low base 0 i ∧
      R*StripStopping.fee i x < amount (lane T (keep K T)) i x H) ∨
    (∀ C : ℝ, 0≤C → ∀ A w : ℕ, ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Light L B D S I J ∧
        ∀ x∈S, x∈rest (cut K T) T h ∧ ∀ r<2^w,
          C < ForestRatio.score (rest (cut K T) T) A (h+w) (x+2^(h+1)*r) (T h)) := by
  by_cases q : Summable (mass (long T base))
  · exact .inr (fun _ c A w => ForestWindowGrid.forced bad (paid K T) q A w c)
  left
  intro R
  by_contra! v
  apply q
  apply control K T a (le_max_right R 0)
  intro i x H e
  exact (v i x H e).trans (mul_le_mul_of_nonneg_right (le_max_left R 0)
    (by unfold StripStopping.fee; positivity))

theorem sufficient (a : Monotone T) {R C : ℝ} (b : 0≤R) (c : 0≤C)
    (v : late K T R) (A w : ℕ)
    (q : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      ∀ x∈rest (cut K T) T h, ∃ r<2^w,
        ForestRatio.score (rest (cut K T) T) A (h+w) (x+2^(h+1)*r) (T h) ≤ C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra z
  have u := ForestWindowGrid.forced ⟨x,p,z⟩ (paid K T) (control K T a b v) A w c
  obtain ⟨k,f,h,l,d,t⟩ := (q.and_eventually u).exists
  obtain ⟨B,D,S,I,J,_,g,s⟩ := t 64 le_rfl (by decide)
  obtain ⟨y,e,_⟩ := ForestPredict.avoid g ∅ (by simp)
  obtain ⟨r,m,n⟩ := f h l d y (s y e).1
  exact (s y e).2 r m |>.not_ge n
#print axioms after
#print axioms before
#print axioms forced
#print axioms sufficient
end
end IslandPortVisitLane
