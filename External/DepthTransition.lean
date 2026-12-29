import HalfGap
import BranchBundle

namespace DepthTransition
open SafeSources LocalDiversity BranchBundle Filter GateTest Classical

/-- On the same set of sources, the short-depth errors are fixed, yet the
differences of the two errors at depth h/8 need many distinct values. -/
def Transition (h x : ℕ) :=
  let S := node h x (h/2)
  (∃ I J : ℕ → ℕ, ∀ D≤h/16, ∀ y∈S,
    Common D (h/2) (x%2^(h/2)) (y/2^(h/2)) (I D) ∧
    Common D (h/2) (x%2^(h/2)+1) (y/2^(h/2)) (J D)) ∧
  (∀ Y, Covers h x (h/2) Y → 2^(StripSigned.K (h/8)) < 2*(h+1)^2*Y.card) ∧
  2^h < (h+1)^2*(2*2^(h/2)*S.card)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(pool h).card ∧
      (pool h).card ≤ 2*((pool h).filter (Transition h)).card := by
  apply ((SafeSources.often bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro h ⟨d,l⟩
  refine ⟨d,(PrefixMass.unrestricted (pool h) h).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro x u
  obtain ⟨p,r⟩ := Finset.mem_filter.mp u
  refine Finset.mem_filter.mpr ⟨p,?_⟩
  let m := h/2
  have f : (pool h).card ≤ 2*2^m*(node h x m).card := r m (by unfold m; omega)
  have z := d.trans_le (Nat.mul_le_mul_left _ f)
  refine ⟨?_,?_,z⟩
  · obtain ⟨I,J,g⟩ := BranchPath.path l (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).2
    refine ⟨I,J,fun D w y _ => ?_⟩
    obtain ⟨a,b,e,q⟩ := g D w
    have A := BranchLift.down (D:=D) (x%2^m) (x/2^m) e (by rw [Nat.mod_add_div];exact a)
    have B := BranchLift.down (D:=D) (x%2^m+1) (x/2^m) q
      (by rw [add_right_comm _ 1,Nat.mod_add_div];exact b)
    exact ⟨⟨e,A,BranchLift.lift _ _ e A⟩,⟨q,B,BranchLift.lift _ _ q B⟩⟩
  intro Y v
  have e := HalfGap.localBound l (le_refl (h/2)) v
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(h+1))
  calc
    _ = 2^h * 2^(StripSigned.K (h/8)+1) := by rw [pow_succ,pow_succ];ring
    _ < (h+1)^2*(2*2^m*(node h x m).card)*2^(StripSigned.K (h/8)+1) :=
      Nat.mul_lt_mul_of_pos_right z (by positivity)
    _ = 2*(h+1)^2*((node h x m).card*2^(m+StripSigned.K (h/8)+1)) := by
      rw [add_assoc m,pow_add 2 m];ring
    _ ≤ _ := by rw [mul_assoc (2*(h+1)^2)];exact Nat.mul_le_mul_left _ e

open IslandRestart IslandPortShear

theorem constant {h x : ℕ} (t : Transition h x) (p : x∈pool h) :
    ∀ D≤h/16, ∃ i j, ∀ y∈node h x (h/2),
      First D y i ∧ First D (y+1) j ∧ skew y D i j = skew x D i j := by
  obtain ⟨I,J,g⟩ := t.1
  intro D l
  have actual (y : ℕ) (q : y∈node h x (h/2)) :
      First D y (I D) ∧ First D (y+1) (J D) ∧
      skew y D (I D) (J D) = skew (x%2^(h/2)) D (I D) (J D) := by
    obtain ⟨u,v⟩ := g D l y q
    have e : x%2^(h/2)+2^(h/2)*(y/2^(h/2)) = y := by
      rw [← (Finset.mem_filter.mp q).2, Nat.mod_add_div]
    unfold Common at u v
    rw [e] at u
    rw [add_right_comm _ 1, e] at v
    exact ⟨u.2.2.1,v.2.2.1,congrArg₂ (· - ·) v.2.2.2 u.2.2.2⟩
  have base := actual x (Finset.mem_filter.mpr ⟨p,rfl⟩)
  refine ⟨I D,J D,fun y q => ?_⟩
  obtain ⟨a,b,e⟩ := actual y q
  exact ⟨a,b,e.trans base.2.2.symm⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthTransition.forced, #[`SafeSources.often, `PrefixMass.unrestricted, `BranchPath.path,
        `BranchLift.down, `BranchLift.lift, `HalfGap.localBound]),
      (`DepthTransition.constant, #[`DepthTransition.Transition, `Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DepthTransition
