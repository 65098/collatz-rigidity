import ForestFanDecode
import ForestFanSafe
namespace ForestFanWords
open GuardDualTable GuardLinkFan GuardLinkSuffix IslandPortRatioFour IslandPortRatioWords
open ForestFanSafe StripLooseAll Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def suffix (u : ℕ) (P : Port n) (i : ℕ) := word (P.D i) P.a u

theorem bound {V : Finset ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {y u : ℕ}
    (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j) (c : u≤cut n)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (t : ∀ v∈V, i v∈(D v).S ∧ mid (D v) (i v)=y) :
    V.card ≤ (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card *
      ((V.image fun v => suffix u (D v) (i v)).card * 2) := by
  rw [← card_range 2,← card_product,← card_product]
  apply card_le_card_of_injOn (fun v => (shift (F.h r-F.h k) (D v) (i v),
    suffix u (D v) (i v),side ((D v).D (i v)) (D v).a (D v).c))
  · exact fun v w => mem_product.mpr ⟨mem_image_of_mem _ w,mem_product.mpr
      ⟨mem_image_of_mem _ w,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩
  intro v w p q e
  obtain ⟨r1,r2⟩ := Prod.mk.inj e
  obtain ⟨r3,r4⟩ := Prod.mk.inj r2
  have m := (t v w).2.trans (t p q).2.symm
  exact (GuardLinkSuffix.decode a l (h v w) (h p q) (t v w).1 (t p q).1 m r1).mp
    (ForestFanDecode.decode a l b (h v w) (h p q) (t v w).1 (t p q).1 m c r3 r4)

theorem repeated (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j) (d : Ok F)
    {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {y q} (m : y∈frequent R D q) :
    ∃ V⊆R, q<V.card ∧ ∃ i : ℕ → ℕ,
      (∀ v∈V, i v∈(D v).S ∧ i v≠(D v).i ∧ Universal (StripLooseKey.amount n+1)
        ((D v).D (i v)) ∧ mid (D v) (i v)=y) ∧
      ∀ u≤cut n, V.card ≤ (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card *
        ((V.image fun v => suffix u (D v) (i v)).card * 2) := by
  obtain ⟨_,V,s,t,_,p⟩ := ForestFanSafe.common a b d h m
  choose! i e using p
  exact ⟨V,s,t,i,fun v w => ⟨(e v w).1,(e v w).2.1,(e v w).2.2.1,(e v w).2.2.2.1⟩,
    fun _ c => bound a l b c (fun v w => h v (s w)) (y:=y)
      (fun v w => ⟨(e v w).1,(e v w).2.2.2.1⟩)⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFanWords.bound, #[`GuardLinkSuffix.decode, `ForestFanDecode.decode,
        `Finset.card_le_card_of_injOn]),
      (`ForestFanWords.repeated, #[`ForestFanSafe.common, `ForestFanWords.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFanWords
