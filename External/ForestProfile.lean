import ForestSparse
import ForestMonotone
import ForestPredict

namespace ForestProfile
open GuardSourceBloom GuardBloomBands ForestSparse BandGrid GateTest Filter
open IslandPortOnline IslandPortPredictBand IslandPortSubgrid Classical
noncomputable section

def Profile (k h x : ℕ) :=
  (∀ r<2^k, Ext DepthPool.pool k r h x) ∧
  ∀ W≥ForestSparse.span h, (h.log2+1)*(ForestPairs.hits h W x).card < 2^W

theorem profile {h k x : ℕ} (m : x ∈ kept dense k h) : Profile k h x := by
  constructor
  · intro r p
    obtain ⟨j,y,u,_,v,q,_⟩ := BandBranch.branch m r p
    exact ⟨j,u,y,(BandBranch.inside v).2,q⟩
  intro W l
  have p := Finset.mem_range.mp (GuardBloomCost.fitsPool h (BandBranch.inside m).2)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (ForestMonotone.bound h x _ W l p))
  rw [← mul_assoc]
  have a := Nat.mul_lt_mul_of_pos_right (ForestSparse.sparse m) (Nat.two_pow_pos (W-ForestSparse.span h))
  rwa [← pow_add,Nat.add_sub_of_le l] at a

def Menu (L B : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) (I J : ℕ → ℕ → ℕ) :=
  ∃ Z : Finset ((Fin B → ℕ) → ℕ → ℕ → ℝ), Z.card ≤ 2^(gain L*B) ∧
    ∀ x∈S, ∃ z∈Z, x∈hits L B D S I J z

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧
        (∀ x∈S, Profile k h x) ∧ ¬Menu L B D S I J := by
  filter_upwards [IslandPortPredictBand.forced dense ForestSparse.paid bad] with k a
  obtain ⟨h,p,b,_,u⟩ := a
  refine ⟨h,p,b,fun L l r => ?_⟩
  obtain ⟨B,D,S,I,J,g,t,q⟩ := u L l r
  refine ⟨B,D,S,I,J,g,fun _ e => profile (Finset.mem_filter.mp (t e)).1,?_⟩
  rintro ⟨Z,z,f⟩
  obtain ⟨x,e,v⟩ := ForestPredict.avoid q Z z
  obtain ⟨y,c,d⟩ := f x e
  exact v y c d

theorem sufficient (L : ℕ) (l : 64≤L) (r : L≤1024)
    (a : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) → ∀ B D S I J,
      Grid h L B D S I J → (∀ x∈S, Profile k h x) → Menu L B D S I J) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨k,f,h,b,c,u⟩ := (a.and_eventually (forced ⟨x,p,n⟩)).exists
  obtain ⟨B,D,S,I,J,g,t,q⟩ := u L l r
  exact q (f h b c B D S I J g t)
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestProfile.profile, #[`ForestSparse.sparse, `ForestMonotone.bound]),
      (`ForestProfile.forced, #[`ForestProfile.profile, `ForestPredict.avoid, `IslandPortPredictBand.forced]),
      (`ForestProfile.sufficient, #[`ForestProfile.forced, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestProfile
