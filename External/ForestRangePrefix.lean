import ForestBandResult

namespace ForestRangePrefix
open ForestGateFamily Clock24 CrossScale Finset

theorem lower {n k : ℕ} {V : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3-42*height n/1000000)≤V.card)
    (H : ∀ i∈V,i<2^(height n/3) ∧ odds i (height n/3)=k) :
    height n/3≤2*k+height n/25 := by
  by_contra! q
  have a := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at a
  have b := ForestWaitTail.tail h (show height n/3≤45*height n/100 by omega)
  have d : height n/3-200*height n/1000000<height n/3-42*height n/1000000 := by omega
  apply (Nat.pow_lt_pow_right (by decide : 1<2) d).not_ge
  apply B.trans
  apply le_trans _ b
  apply card_le_card
  intro i I
  exact mem_filter.mpr ⟨mem_range.mpr (H i I).1,by rw [(H i I).2];exact q⟩

theorem column {n k u : ℕ} {A : Finset ℕ} (h : 2^128≤n)
    (inj : Set.InjOn (fun x=>(x%2^(height n/3),run x u)) A)
    (O : ∀ x∈A,odds x (height n/3)=k) (x : ℕ) (_X : x∈A)
    (D : 2^(height n/3-42*height n/1000000)≤(A.filter fun y=>run y u=run x u).card) :
    height n/3≤2*k+height n/25 := by
  let r := height n/3
  let S := A.filter fun y => run y u=run x u
  have eq : (S.image fun y => y%2^r).card=S.card := by
    apply card_image_of_injOn
    intro y Y z Z e
    obtain ⟨l,m⟩ := mem_filter.mp Y
    obtain ⟨w,v⟩ := mem_filter.mp Z
    exact inj l w (Prod.ext e (m.trans v.symm))
  apply lower h (D.trans eq.ge)
  intro i I
  obtain ⟨y,Y,rfl⟩ := mem_image.mp I
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),
    (ForestMixedPrefix.prefix (x:=y%2^r) (y:=y) (r:=r) (Nat.mod_mod ..) r le_rfl).1.trans
      (O y (mem_filter.mp Y).1)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangePrefix.lower, #[`ForestOddTight.scale,`ForestWaitTail.tail,`Finset.card_le_card]),
      (`ForestRangePrefix.column, #[`ForestRangePrefix.lower,`ForestMixedPrefix.prefix,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangePrefix
