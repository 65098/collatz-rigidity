import ForestPairResult

namespace ForestPairBand
open Finset ForestGateFamily

def Band (n u p z w : ℕ) := ∃ R<2^(u-height n/3)*(5*height n+1),
    Nat.ModEq (3^p) (2^(u-height n/3)*z) (2^(u-height n/3)*w+R) ∨
    Nat.ModEq (3^p) (2^(u-height n/3)*w) (2^(u-height n/3)*z+R)

theorem band {n u p d k M z w : ℕ} (P:p≤5*height n) (D:height n/3≤d)
    (U:d≤u) (F:ForestPairResult.Fits (u-d) p (p-k) M z w) : Band n u p z w := by
  obtain ⟨e,_,L,R⟩ := F
  have E : e < 2^(u-d)*(5*height n+1) :=
    lt_of_le_of_lt (show e≤2^(u-d)*(p-k) by omega)
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _))
  have eq : d-height n/3+(u-d)=u-height n/3 := by omega
  refine ⟨2^(d-height n/3)*e,?_,?_⟩
  · have t := Nat.mul_lt_mul_of_pos_left E (Nat.two_pow_pos (d-height n/3))
    rwa [←mul_assoc,←pow_add,eq] at t
  rcases R with a|a
  · left
    have t := a.mul_left (2^(d-height n/3))
    rwa [mul_add,←mul_assoc,←mul_assoc,←pow_add,eq] at t
  · right
    have t := a.mul_left (2^(d-height n/3))
    rwa [mul_add,←mul_assoc,←mul_assoc,←pow_add,eq] at t

theorem count {n u p z : ℕ} {V : Finset ℕ} (H:∀ w∈V,Band n u p z w) :
    (V.image fun w=>w%3^p).card ≤ 2*(2^(u-height n/3)*(5*height n+1)) := by
  classical
  let s := u-height n/3
  let b := 2^s*(5*height n+1)
  let A := V.image fun w=>w%3^p
  have pick : ∀ i : ↥A, ∃ w R : ℕ, w%3^p=i.val ∧ R<b ∧
      (Nat.ModEq (3^p) (2^s*z) (2^s*w+R) ∨ Nat.ModEq (3^p) (2^s*w) (2^s*z+R)) := by
    intro i
    obtain ⟨w,I,e⟩ := mem_image.mp i.property
    obtain ⟨r,a,d⟩ := H w I
    exact ⟨w,r,e,a,d⟩
  choose w R E using pick
  let P := fun i => Nat.ModEq (3^p) (2^s*z) (2^s*w i+R i)
  let f : ↥A → Bool × Fin b := fun i => (decide (P i),⟨R i,(E i).2.1⟩)
  have inj : Function.Injective f := by
    intro i j eq
    have e : P i ↔ P j := by simpa [f] using congrArg Prod.fst eq
    have r : R i=R j := congrArg (fun x => x.2.val) eq
    apply Subtype.ext
    rw [←(E i).1,←(E j).1]
    by_cases a : P i
    · have d := a.symm.trans (e.mp a)
      rw [r] at d
      exact ForestPairMod.uniq d
    · have d := (E i).2.2.resolve_left a
      rw [r] at d
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow p s (by decide : Nat.Coprime 3 2))
        (d.trans ((E j).2.2.resolve_left (mt e.mpr a)).symm)
  simpa [A,b,s] using Fintype.card_le_of_injective f inj

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairBand.band, #[`Nat.ModEq.mul_left,`Nat.mul_lt_mul_of_pos_left]),
      (`ForestPairBand.count, #[`ForestPairMod.uniq,`Fintype.card_le_of_injective])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairBand
