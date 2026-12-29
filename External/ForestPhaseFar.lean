import ForestPhaseResult

namespace ForestPhaseFar
open ForestGateFamily Clock24 CrossScale Finset

theorem far {n u k : ℕ} {A:Finset ℕ} (h:2^128≤n)
    (inj:Set.InjOn (fun x=>(x%2^(height n/3),run x u)) A)
    (K:height n/10≤k) (O:∀ x∈A,odds x (height n/3)=k)
    (D:∀ x∈A,2^(height n/3-42*height n/1000000)≤(A.filter fun y=>run y u=run x u).card)
    (x) (X:x∈A) :
    2^(height n/3-43*height n/1000000)≤
      (A.filter fun y=>run y u=run x u ∧ 2^(9*height n/100)≤
        Nat.dist (run (x%2^(height n/3)) (height n/3)) (run (y%2^(height n/3)) (height n/3))).card := by
  let r := height n/3
  let b := 2^(9*height n/100)
  let a := run (x%2^r) r
  let S := A.filter fun y => run y u=run x u
  let F := fun y => b≤Nat.dist a (run (y%2^r) r)
  let B := S.filter fun y => ¬F y
  let V := B.image fun y => y%2^r
  have eq : V.card=B.card := by
    apply card_image_of_injOn
    intro y Y z Z e
    obtain ⟨l,m⟩ := mem_filter.mp (mem_filter.mp Y).1
    obtain ⟨w,v⟩ := mem_filter.mp (mem_filter.mp Z).1
    exact inj l w (Prod.ext e (m.trans v.symm))
  have odd (y) (Y : y∈V) : odds y r=k := by
    obtain ⟨z,Z,rfl⟩ := mem_image.mp Y
    exact ((ForestMixedPrefix.prefix (x:=z) (y:=z%2^r) (r:=r)
      (Nat.mod_mod ..).symm r le_rfl).1).symm.trans (O z (mem_filter.mp (mem_filter.mp Z).1).1)
  have sub : (V.image fun y => run y r) ⊆ Ico (a-b) (a+b) := by
    intro y Y
    obtain ⟨z,Z,rfl⟩ := mem_image.mp Y
    obtain ⟨w,W,rfl⟩ := mem_image.mp Z
    have m := (mem_filter.mp W).2
    unfold F Nat.dist at m
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have small := (ForestSplitFiber.card odd).trans (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [eq,Nat.card_Ico] at small
  have size := (StripPoolRates.room h).1
  have fee : B.card ≤ 2^(r-43*height n/1000000) := by
    apply small.trans
    apply le_trans (Nat.mul_le_mul_right _ (show a+b-(a-b) ≤ b*2 by omega))
    unfold b
    rw [←pow_succ,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  have total : 2^(r-43*height n/1000000)*2≤S.card := by
    rw [←pow_succ]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold r;omega)) (D x X)
  have split : (S.filter F).card+B.card=S.card := card_filter_add_card_filter_not F
  have w : 2^(r-43*height n/1000000)≤(S.filter F).card := by omega
  simpa only [S,F,r,b,a,filter_filter] using w

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseFar.far, #[`ForestSplitFiber.card,`ForestMixedPrefix.prefix,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseFar
