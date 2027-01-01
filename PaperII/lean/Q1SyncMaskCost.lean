import Q1SyncMask

/-! Deterministic interface to estimates for a finite list P of low bits.
On the analytic side only a single list of residues of x itself is needed. -/
noncomputable section
namespace Q1Sync
open scoped Classical
open RankAudit RankAudit.Clock Finset Filter Topology

theorem bias_u {E : ℕ → Finset ℕ}
    (lim : Tendsto (fun t => proportion t (E t)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) (l : ℕ) :
    ∃ t ≥ l, ∃ u : ℝ, 0 < u ∧ u ≤ 1/8 ∧
      4 * (E t).card * (1/2+2*u)^t < ε := by
  obtain ⟨t,ht,q,lo,hi,h⟩ := choose_bias lim ε he l
  refine ⟨t,ht,(q-1/2)/2,by linarith,by linarith,?_⟩
  rwa [show 1/2+2*((q-1/2)/2)=q by ring]

theorem mask_u (ε : ℝ) (he : 0 < ε) (l : ℕ) :
    ∃ t ≥ l, ∃ u : ℝ, 0 < u ∧ u ≤ 1/8 ∧
      4 * (mask t).card * (1/2+2*u)^t < ε :=
  bias_u mask_zero ε he l

theorem mask_sub (t : ℕ) : mask t ⊆ range (2^t) := by
  intro x h
  rcases mem_union.mp h with u|v
  · exact (mem_filter.mp u).1
  · obtain ⟨z,_,rfl⟩ := mem_image.mp v
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))

def capCost (w : Window) (X : ℕ) := w.cost fun y => (cap (w.rows y) X).card
def codeCost (w : Window) (t : ℕ) (P : Finset ℕ) :=
  w.cost fun y => (marked P t (w.rows y)).card

theorem indicator (w : Window) (t : ℕ) (P : Finset ℕ) :
    codeCost w t P =
    w.cost fun y => ∑ x ∈ w.rows y, (if x%2^t ∈ P then (1:ℝ) else 0) := by
  simp only [codeCost,marked,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem combined (Y X b d t : ℕ) :
    let w := shell Y X b d
    w.breakCost + w.holeCost ≤ 2*earlyCost w t + capCost w X + topCost w d +
      2*codeCost w t (mask t) := by
  intro w
  unfold Window.breakCost Window.holeCost earlyCost capCost topCost codeCost
  rw [← scale,← scale,← Window.cost_add,← Window.cost_add,← Window.cost_add,
    ← Window.cost_add]
  apply Window.cost_mono
  intro y hy
  have sub : marked (mask t) t (high (w.rows y) y t) ⊆ marked (mask t) t (w.rows y) :=
    filter_subset_filter _ sdiff_subset
  have e := common_bound y X b d t (shell_odd hy)
  have h := e.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  exact_mod_cast h

/-- In particular the input for the endpoint J does not use the division test. -/
theorem single (Y X b d t : ℕ) :
    let w := shell Y X b d
    w.breakCost ≤ earlyCost w t + capCost w X + codeCost w t (badAdd t) := by
  intro w
  unfold Window.breakCost earlyCost capCost codeCost
  rw [← Window.cost_add,← Window.cost_add]
  apply Window.cost_mono
  intro y hy
  have a : missAdd (w.rows y) t = marked (badAdd t) t (w.rows y) := by
    ext x
    simp only [missAdd,marked,mem_filter,add_iff]
  rw [← a]
  exact_mod_cast breaks_le y X b d t (shell_odd hy)

#print axioms mask_u
#print axioms mask_sub
#print axioms indicator
#print axioms combined
#print axioms single
end Q1Sync
