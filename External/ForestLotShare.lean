import ForestLotMass
import IslandPortRatioLotSpread
namespace ForestLotShare
open ForestLotMass IslandPortRatioLotDual IslandPortRatioLotShield StripPoolShieldHistory
open StripPoolPolicy StripPoolOnline StripPoolSample GuardDualTable GuardDualSlope StripPoolFlow
open ForestGateFamily Finset Classical Filter GateTest
noncomputable section

def target {n : ℕ} (D : ℕ → Data n) (i z : ℕ) := ∃ j b,out (D i) j b=z

/-- A small subcollection cannot receive even a fixed fraction of the unit row masses. -/
def Diffuse {n : ℕ} (S : Finset ℕ) (D : ℕ → Data n) :=
  ∀ (U : Finset ℕ) (R : ℕ → ℕ) (s : ℕ) (d : ℕ → ℤ) (C : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
    (∑ i∈S,R i)≤2^s → Visits n (target D) S U R d C w → (∀ i∈S,row U w i=1) →
    ∀ V⊆U,∀ k : ℕ,(S.card:ℝ)≤k*(∑ j∈V,loadV S w j) →
      2^(983*height n/1000-13)<V.card*k^2*(s+3)

theorem diffuse {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}
    (a : 2^128≤n) (h : Bundle f S D) : Diffuse S D := by
  intro U R s d C w H b unit V sub k lower
  have e := ForestLotMass.mass a (S:=S) (A:=target D) (by
    intro i I z Z
    obtain ⟨j,c,rfl⟩ := Z
    obtain ⟨_,_,_,m⟩ := (h.2.1 i I).2.2
    exact (m j c).2) (by
    intro i I j J ne v u Y Z
    obtain ⟨l,c,rfl⟩ := Y
    obtain ⟨m,b,rfl⟩ := Z
    exact h.2.2 i I j J ne l c m b) H b (M:=1)
    (fun i I => by rw [unit i I];norm_num) (fun i I => (unit i I).le)
  rw [one_pow,mul_one] at e
  let Q := S.card+8*GuardLinkTopWindow.K n*(s+2)
  have small : (∑ j∈V,loadV S w j)^2≤(V.card:ℝ)*Q :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sq_nonneg (loadV S w j))).trans e)
      (Nat.cast_nonneg _))
  have g : (S.card:ℝ)^2≤(V.card:ℝ)*k^2*Q := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) lower 2).trans
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left small (sq_nonneg (k:ℝ))).trans_eq (by ring)
  apply IslandPortRatioLotSpread.floorBound a h.1
  change S.card^2≤V.card*k^2*Q
  exact_mod_cast g

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ IslandPortRatioLotSpread.Spread S D ∧ Diffuse S D := by
  apply (IslandPortRatioLotSpread.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,g⟩
  exact ⟨a,f,o,h,S,D,t,g,diffuse a t⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestLotShare.diffuse, #[`ForestLotMass.mass, `sq_sum_le_card_mul_sum_sq,
        `IslandPortRatioLotSpread.floorBound, `Finset.sum_le_sum_of_subset_of_nonneg]),
      (`ForestLotShare.forced, #[`ForestLotShare.diffuse, `IslandPortRatioLotSpread.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLotShare
