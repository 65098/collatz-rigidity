import StripVolume
import GuardWalkRich

namespace ForestLow
open ActiveWalk StripVolume GuardRankNoise Classical

theorem bound (D : ActiveWalk.Budget) {i x : ℕ} (p : x<2^(i+1))
    (q : x∉StripLaw.except i) (K H : ℕ) :
    ForestReturn.volume (StripVolume.low K) i x H ≤ 14*((K:ℝ)+1)*(1+D.B+K) := by
  have e : StripRegular.good (arm x (i+1)) (arm (x+1) (i+1)) := by
    by_contra v
    exact q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p,v⟩)
  obtain ⟨s,a,b,_⟩ := e
  apply (StripVolume.reindex _ _ _ _ _ (StripVolume.lowFlag (i:=i) (x:=x) a K)).trans
  apply (Sharp.spend D _ _ _).trans
  apply (Sharp.capCharge D _ _).trans
  apply mul_le_mul (Sharp.capCost _).2 _ (add_nonneg (D.free _) (Nat.cast_nonneg _))
    (by unfold width; positivity)
  have m : ((min s.1 K:ℕ):ℝ)≤K := by exact_mod_cast min_le_right _ _
  have t : live s≤1 := by unfold live;split <;> norm_num
  linarith only [D.capOne s,b,m,mul_le_mul_of_nonneg_left t (by linarith [D.pos] : 0≤D.B)]

open Lean in
run_cmd do
  let n := `ForestLow.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`StripVolume.reindex, `StripVolume.lowFlag, `ActiveWalk.Sharp.capCharge, `ActiveWalk.Budget.capOne] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLow
