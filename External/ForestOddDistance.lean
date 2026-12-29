import ForestOddFamily
namespace ForestOddDistance
open Clock24 CrossScale Finset ForestOddRank

noncomputable def diff (x y t q : ℕ) := (range q).filter fun i => stamp x t i ≠ stamp y t i
noncomputable def times (x y t q : ℕ) :=
  (range t).filter fun j => run y j%2=1 ∧ odds y j∈diff x y t q

private theorem rise {x i j : ℕ} (a : i<j) (h : run x i%2=1) : odds x i<odds x j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤j from a)
  rw [ChargeLanding.splitOdds,odds,h]
  omega

private theorem uniq {x i j : ℕ} (a : run x i%2=1) (b : run x j%2=1)
    (e : odds x i=odds x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((rise l a).ne e).elim
  · exact l
  · exact ((rise l b).ne e.symm).elim

theorem bound (x y t q : ℕ) : (times x y t q).card ≤ (diff x y t q).card := by
  apply card_le_card_of_injOn (odds y)
  · exact fun _ h => (mem_filter.mp h).2.2
  exact fun _ a _ b => uniq (mem_filter.mp a).2.1 (mem_filter.mp b).2.1

private theorem keep {x y z t q : ℕ} (Y : odds y t=q) (Z : odds z t=q)
    (d : diff x y t q=diff x z t q) (e : times x y t q=times x z t q)
    (j : ℕ) (l : j<t) (a : run y j%2=1) : run z j%2=1 := by
  by_cases h : odds y j∈diff x y t q
  · have m : j∈times x y t q := mem_filter.mpr ⟨mem_range.mpr l,a,h⟩
    rw [e] at m
    exact (mem_filter.mp m).2.1
  have c := rise l a
  have m := mem_range.mpr (c.trans_eq Y)
  have w : stamp x t (odds y j)=stamp y t (odds y j) :=
    by_contra fun ne => h (mem_filter.mpr ⟨m,ne⟩)
  rw [d] at h
  have v : stamp x t (odds y j)=stamp z t (odds y j) :=
    by_contra fun ne => h (mem_filter.mpr ⟨m,ne⟩)
  obtain ⟨i,_,p,b,f⟩ := value c
  obtain ⟨k,_,_,g,u⟩ := value (c.trans_eq (Y.trans Z.symm))
  have eq := f.symm.trans (w.symm.trans (v.trans u))
  have r := Nat.pow_right_injective (by decide : 1<2) eq
  rw [←uniq b a p,r]
  exact g

theorem recover {x y z t q : ℕ} (Y : odds y t=q) (Z : odds z t=q)
    (d : diff x y t q=diff x z t q) (e : times x y t q=times x z t q) : y%2^t=z%2^t := by
  apply ForestMixedPrefix.converse
  intro j l
  have v := keep Y Z d e j l
  have w := keep Z Y d.symm e.symm j l
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddDistance.bound, #[`Finset.card_le_card_of_injOn,``uniq]),
      (`ForestOddDistance.recover, #[`ForestMixedPrefix.converse,``keep])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddDistance
