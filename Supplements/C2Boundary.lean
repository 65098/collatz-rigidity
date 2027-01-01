import TreeGrid
import LockGoal
import SkewDiversity
import LocalPhase

namespace C2Boundary
open Classical Finset GateTest Filter IslandPortSubgrid TreeGrid DepthEntropy LockGoal
def All : Prop := ∀ x, 0 < x → Converges x

theorem noKeep (a : All) (h x : ℕ) : ¬ StripClockCost.keep h x := by
  intro p
  exact p.1.1.2.2 (a _ (Nat.succ_pos x))

theorem noSource (a : All) (h : ℕ) : SourceDensity.pool h = ∅ := by
  exact eq_empty_of_forall_notMem fun x p => noKeep a h x (mem_filter.mp p).2

theorem noSafe (a : All) (h : ℕ) : SafeSources.pool h = ∅ := by
  simp [SafeSources.pool,noSource a]

theorem grid_iff (w d L : ℕ) (p : 64≤L) (r : L≤1024) :
    (∀ᶠ h : ℕ in atTop, ∀ B D S I J, Grid h L B D S I J → Branches w d h S →
      ¬Costly L B (2^(h/256)) D S I J) ↔ All := by
  refine ⟨fun q => CollatzGoal.criterion.mpr (TreeGrid.sufficient w d L p r q),?_⟩
  intro a
  refine Eventually.of_forall ?_
  intro h B D S I J u _ e
  have z : S = ∅ := by
    have q := u.1
    simpa [DepthPool.pool,noSafe a] using q
  have b := e ∅ (by simp [z])
  simp at b

theorem cheap_iff :
    (∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ h in atTop, Cheap h (b h)) ↔ All := by
  constructor
  · rintro ⟨_,s,q⟩
    exact CollatzGoal.criterion.mpr (LockGoal.sufficient s q)
  intro a
  refine ⟨fun _ => 0,summable_zero,Eventually.of_forall ?_⟩
  intro h
  exact ⟨∅,fun _ => ∅,fun _ => 0,fun _ => 0,by simp [core,noSource a]⟩

theorem cluster_iff :
    (∀ᶠ h : ℕ in atTop, ∀ R, ¬LocalPhase.Cluster h R) ↔ All := by
  refine ⟨fun q => CollatzGoal.criterion.mpr (LocalPhase.sufficient q),?_⟩
  intro a
  refine Eventually.of_forall ?_
  intro h R r
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt r.2.1)
  obtain ⟨y,_,u,_⟩ := r.1.1.1 x hx
  exact noKeep a h y u

theorem skew_iff :
    (∀ᶠ h : ℕ in atTop, ∃ Y : Finset ℝ, SkewDiversity.Values h Y ∧
      (h+1)^2*Y.card ≤ 2^(StripSigned.K (h/8))) ↔ All := by
  refine ⟨fun q => CollatzGoal.criterion.mpr (SkewDiversity.sufficient q),?_⟩
  intro a
  exact Eventually.of_forall fun h => ⟨∅,by simp [SkewDiversity.Values,noSafe a]⟩

#print axioms noKeep
#print axioms noSource
#print axioms noSafe
#print axioms grid_iff
#print axioms cheap_iff
#print axioms cluster_iff
#print axioms skew_iff
end C2Boundary
