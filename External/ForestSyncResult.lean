import ForestSyncCore
import ForestMergeResult
import GuardLinkMergeShift
namespace ForestSyncResult
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
open ForestLotMerge ForestMergePrefix ForestLotDigits
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}

open ForestSyncCore GuardLinkMergeCode GuardLinkFlowReal GuardLinkMergeShift

def Aligned (U : Finset ℕ) (D : ℕ → Data n) :=
  ∀ v∈U,∃ W⊆U,v∈W ∧ 2^(78*height n/1000)<W.card ∧ ∃ t : Times n,
    (∀ i∈W,∀ j∈W,Together (D i) (D j) t) ∧
    ∀ r≤78*height n/1000,∃ P⊆W,2^(78*height n/1000-r)<P.card ∧
      ∀ i∈P,∀ j∈P,∀ l b,source (D i) l b<source (D j) l b → ∀ u≤r,
        run (source (D i) l b) u<run (source (D j) l b) u ∧
        odds (source (D i) l b) u=odds (source (D j) l b) u

theorem aligned (a : 2^128≤n) (h : Bundle f S D) :
    ∃ U⊆S,2^(988*height n/1000)<U.card ∧ Aligned U D ∧
      (∀ i∈U,∀ j∈U,∀ l m,∀ p q : ℕ,run ((D i).z l) p≠run ((D j).v m) q) := by
  obtain ⟨U,s,c,e⟩ := rich a h
  have ok (i) (I : i∈U) := (h.2.1 i (s I)).2.1
  refine ⟨U,s,c,?_,?_⟩
  · intro v V
    obtain ⟨W,w,z,d,t,g⟩ := e v V
    refine ⟨W,w,z,d,t,g,?_⟩
    intro r R
    obtain ⟨P,p,big,m⟩ := share (fun i => offset (D i)) r (78*height n/1000-r)
      (by rw [Nat.add_sub_of_le R];exact d)
    refine ⟨P,p,big,?_⟩
    intro i I j J l b lt u le
    apply early lt _ le
    rw [GuardLinkMergeShift.split (ok i (w (p I))),GuardLinkMergeShift.split (ok j (w (p J)))]
    have x := g i (p I) j (p J)
    rw [x.2.1,(x.1 l).1]
    exact Nat.ModEq.add_right _ (Nat.ModEq.add_right _ (m i I j J : offset (D i) ≡ offset (D j) [MOD 2^r]))
  intro i I j J l m p q eq
  obtain ⟨_,_,_,_,_,_,yes,_⟩ := (ok i I).2 l
  obtain ⟨_,_,_,_,_,_,_,no⟩ := (ok j J).2 m
  have y := (WordCover.reach _ p).mp yes
  rw [eq] at y
  exact no ((WordCover.reach _ q).mpr y)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ IslandPortRatioLotSpread.Spread S D ∧ Diffuse S D ∧ (∃ U⊆S,2^(988*height n/1000)<U.card ∧ Aligned U D ∧
        (∀ i∈U,∀ j∈U,∀ l m,∀ p q : ℕ,run ((D i).z l) p≠run ((D j).v m) q)) ∧
        ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits S D k := by
  apply (ForestLotDigits.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,g,w,k⟩
  exact ⟨a,f,o,h,S,D,t,g,w,aligned a t,k⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestSyncResult.aligned, #[`ForestSyncCore.rich, `ForestMergePrefix.share,
        `ForestMergePrefix.early, `GuardLinkMergeShift.split, `WordCover.reach]),
      (`ForestSyncResult.forced, #[`ForestSyncResult.aligned, `ForestLotDigits.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSyncResult
