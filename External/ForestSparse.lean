import ForestFraction
import ForestDyadic
import ForestGap

namespace ForestSparse
open GuardSourceGrid GuardSourceBloom BandClean GuardBloomBands GateTest Filter
open GuardSourceTower ForestFraction ForestPairs
noncomputable section

def scale (i : ℕ) := 2^(i+1)*(i+1)^3
def span (h : ℕ) := (scale h.log2)^2-(h+1)
def dense (h : ℕ) := heavy h (span h) (h.log2+1)

theorem paid : Summable (mass dense) := by
  obtain ⟨C,p,v⟩ := ForestFraction.cap
  apply ForestDyadic.paid dense C
  intro i h m
  obtain ⟨l,u⟩ := Finset.mem_Ico.mp m
  have e := (Nat.log2_eq_iff ((Nat.two_pow_pos i).trans_le l).ne').mpr ⟨l,u⟩
  have z : h+1 ≤ (scale i)^2 := by
    have a : 2^(i+1) ≤ scale i := Nat.le_mul_of_pos_right _ (by positivity)
    have b : 0 < scale i := by unfold scale; positivity
    exact (Nat.succ_le_of_lt u).trans (a.trans (by nlinarith))
  have eq : h+1+span h=(scale i)^2 := by unfold span; rw [e,Nat.add_sub_of_le z]
  change mass (heavyFamily (span h) (h.log2+1)) h ≤ _
  rw [e]
  apply (v h (span h) (i+1) (scale i) (by change 0 < scale i; unfold scale; positivity) eq).trans
  unfold scale GuardBloomWindow.rent
  push_cast
  rw [pow_succ]
  field_simp
  nlinarith [mul_nonneg p (Nat.cast_nonneg (α:=ℝ) i)]

theorem sparse {h x H k d : ℕ} (m : x ∈ rows (clean dense H) k d h) :
    (h.log2+1)*(hits h (span h) x).card < 2^(span h) := by
  classical
  by_contra! b
  exact (Finset.mem_sdiff.mp (sub _ _ _ _ m)).2
    (Finset.mem_filter.mpr ⟨(BandBranch.inside m).2,b⟩)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^(h+1)<(h+1)^2*(BandGrid.kept dense k h).card ∧
      ∀ x ∈ BandGrid.kept dense k h,
        (∀ r<2^k, Ext DepthPool.pool k r h x) ∧
        (h.log2+1)*(hits h (span h) x).card < 2^(span h) := by
  filter_upwards [BandClean.twice bad dense paid] with k a
  obtain ⟨h,l,b,c⟩ := a
  refine ⟨h,l,b,c,fun x e => ⟨?_,sparse e⟩⟩
  intro r p
  obtain ⟨j,y,u,_,v,q,_⟩ := BandBranch.branch e r p
  exact ⟨j,u,y,(BandBranch.inside v).2,q⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSparse.paid, #[`ForestFraction.cap, `ForestDyadic.paid]),
      (`ForestSparse.sparse, #[`BandBranch.inside, `GuardSourceGrid.sub]),
      (`ForestSparse.forced, #[`BandClean.twice, `ForestSparse.paid, `ForestSparse.sparse, `BandBranch.branch])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSparse
