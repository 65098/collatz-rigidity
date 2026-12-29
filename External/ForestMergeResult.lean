import ForestMergePrefix
namespace ForestMergeResult
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
open ForestLotMerge ForestMergePrefix ForestLotDigits
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}

def Forks (S : Finset ℕ) (D : ℕ → Data n) :=
  ∃ U⊆S,2^(988*height n/1000)<U.card ∧ ∀ j : Coord n,∀ i∈U,
    ∃ t≤height n,run (start D j i) t≤2^(91*height n/100) ∧
    ∀ r≤78*height n/1000, ∃ W⊆U,2^(78*height n/1000-r)<W.card ∧ r<t ∧
      (∀ k∈W,run (start D j k) t=run (start D j i) t ∧
        odds (start D j k) t=odds (start D j i) t) ∧
      ∀ k∈W,∀ l∈W,start D j k<start D j l → ∀ u≤r,
        run (start D j k) u<run (start D j l) u ∧ odds (start D j k) u=odds (start D j l) u

theorem forks (a : 2^128≤n) (b : Bundle f S D) : Forks S D := by
  obtain ⟨U,s,c,h⟩ := merge a b
  refine ⟨U,s,c,?_⟩
  intro j i I
  obtain ⟨t,T,z,d⟩ := h j i I
  refine ⟨t,T,z,?_⟩
  intro r R
  obtain ⟨W,w,big,e⟩ := share (start D j) r (78*height n/1000-r)
    (by rw [Nat.add_sub_of_le R];exact d)
  have sub : W⊆U := w.trans (filter_subset ..)
  have same (k) (K : k∈W) := (mem_filter.mp (w K)).2
  have first (k) (K : k∈W) (l) (L : l∈W) (g : start D j k<start D j l)
      (u) (v : u≤r) := early g (e k K l L) v
  refine ⟨W,sub,big,?_,same,first⟩
  by_contra! le
  have small : W.card≤1 := by
    apply card_le_one.mpr
    intro k K l L
    have eq := (same k K).1.trans (same l L).1.symm
    rcases lt_trichotomy (start D j k) (start D j l) with g|g|g
    · exact ((first k K l L g t le).1.ne eq).elim
    · by_contra ne
      have p := (b.2.2 k (s (sub K)) l (s (sub L)) ne j.1 j.2 j.1 j.2).1.1
      unfold start at g
      rw [g] at p
      exact p ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
    exact ((first l L k K g t le).1.ne eq.symm).elim
  exact (big.trans_le small).not_ge (Nat.two_pow_pos _)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ IslandPortRatioLotSpread.Spread S D ∧ Diffuse S D ∧ Forks S D ∧
        ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits S D k := by
  apply (ForestLotDigits.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,g,w,k⟩
  exact ⟨a,f,o,h,S,D,t,g,w,forks a t,k⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestMergeResult.forks, #[`ForestLotMerge.merge, `ForestMergePrefix.share,
        `ForestMergePrefix.early, `Finset.card_le_one]),
      (`ForestMergeResult.forced, #[`ForestMergeResult.forks, `ForestLotDigits.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMergeResult
