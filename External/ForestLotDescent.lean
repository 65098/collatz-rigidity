import ForestOddsWeight
import ForestOddsPrice
import ForestOddsDrop
namespace ForestLotDescent
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable GuardDualSlope
open StripNearTest Clock24 CrossScale Finset Classical ForestLotShare
noncomputable section

def Small (B z : ℕ) := ∃ t≤B,run z t≤2^(91*B/100)
def Good {n : ℕ} (D : Data n) := ∀ j b,Small (height n) (out D j b)

theorem few {B : ℕ} (a : 1000000≤B) (S : Finset ℕ) (z : ℕ → ℕ)
    (inj : Set.InjOn z S) (high : ∀ i∈S,z i<2^B)
    (bad : ∀ i∈S,¬Small B (z i)) : S.card≤2^(987*B/1000) := by
  let w := fun x => 4^odds x B*3^(B-odds x B)
  have e : (∑ i∈S,w (z i))≤7^B := by
    rw [←sum_image inj]
    apply le_trans _ (ForestOddsWeight.weight B).le
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    exact image_subset_iff.mpr fun i I => mem_range.mpr (high i I)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<7^B)
  calc
    _ = ∑ _i∈S,7^B := by simp
    _ ≤ ∑ i∈S,2^(987*B/1000)*w (z i) := by
      apply sum_le_sum
      intro i I
      have q : 57*B<100*odds (z i) B := lt_of_not_ge fun l =>
        bad i I (ForestOddsDrop.drop a (high i I).le l)
      exact (ForestOddsPrice.price a (ForestGateFiber.oddCount ..) q).le
    _ ≤ _ := by rw [←mul_sum];exact Nat.mul_le_mul_left _ e

theorem rows {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
    (a : 2^128≤n) (h : Bundle f S D) :
    ∃ V⊆S,S.card≤V.card+2^(987*height n/1000)+1 ∧ ∀ i∈V,Good (D i) := by
  let V := S.filter fun i => Good (D i)
  let T := S \ V
  have t : T⊆S := sdiff_subset
  have ex (i) (I : i∈T) : ∃ j b,¬Small (height n) (out (D i) j b) := by
    have m : ¬Good (D i) := fun g => (mem_sdiff.mp I).2 (mem_filter.mpr ⟨t I,g⟩)
    unfold Good at m
    push Not at m
    exact m
  choose! j b bad using ex
  let z := fun i => out (D i) (j i) (b i)
  have inj : Set.InjOn z T := by
    intro i I k K eq
    by_contra ne
    have d := (h.2.2 i (t I) k (t K) ne (j i) (b i) (j k) (b k)).1.1
    unfold z at eq
    rw [eq] at d
    exact d ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have top (i) (I : i∈T) : z i≤2^height n := by
    obtain ⟨_,_,_,m⟩ := (h.2.1 i (t I)).2.2
    exact (mem_Ioc.mp (m (j i) (b i)).2).2
  have bound : T.card≤2^(987*height n/1000)+1 := by
    by_cases u : ∃ i∈T,z i=2^height n
    · obtain ⟨i,I,e⟩ := u
      have l := few (StripPoolRates.room a).1 (T.erase i) z (inj.mono (erase_subset ..))
        (fun k K => lt_of_le_of_ne (top k (mem_erase.mp K).2)
          (fun r => (mem_erase.mp K).1 (inj (mem_erase.mp K).2 I (r.trans e.symm))))
        (fun k K => bad k (mem_erase.mp K).2)
      have := card_erase_add_one I
      omega
    exact (few (StripPoolRates.room a).1 T z inj
      (fun i I => lt_of_le_of_ne (top i I) (fun e => u ⟨i,I,e⟩)) bad).trans (Nat.le_succ _)
  have sub : V⊆S := filter_subset ..
  have e : T.card=S.card-V.card := card_sdiff_of_subset sub
  exact ⟨V,sub,by omega,fun i I => (mem_filter.mp I).2⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestLotDescent.few, #[`ForestOddsWeight.weight, `ForestOddsDrop.drop,
        `ForestOddsPrice.price, `ForestGateFiber.oddCount]),
      (`ForestLotDescent.rows, #[`ForestLotDescent.few, `StripPoolRates.room,
        `Finset.card_erase_add_one, `Finset.card_sdiff_of_subset])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLotDescent
