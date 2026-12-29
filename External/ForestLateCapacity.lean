import StripTriNetwork
import ForestTriRight

namespace ForestLateCapacity
open GuardDualTable ForestGateFamily StripTriNetwork StripTriGraph CrossScale Finset Classical
variable {n : ℕ}

theorem size (a : 5000≤n) : 100*(n+1)≤height n := by
  have b := Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (show 5001≤n+1 by omega) 5)
  rw [← pow_succ, show 5+1=6 by rfl] at b
  unfold height
  omega

theorem inside (a : 5000≤n) (D : Data n) (j r k : Fin (n+1)) :
    (slice D j r k).image Prod.snd ⊆ Ioc (2^(height n-1)) (2^height n) := by
  intro y u
  obtain ⟨e,p,rfl⟩ := mem_image.mp u
  have v : Actual n (D.h j) (D.h r) (D.h k) (StripTriGraph.code D j r k) e :=
    (mem_filter.mp (mem_filter.mp p).1).2
  obtain ⟨F,_,_,s,t,_,_,_,_,rfl⟩ := v
  obtain ⟨b,g,_,l,_⟩ := (ok t).2 s
  have m := size a
  have f : 0<F.t s := by
    by_contra! z
    have x := l.1.trans_le l.2.1
    rw [Nat.eq_zero_of_le_zero z,run] at x
    have h := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp g).1)).2.1
    have w := b.1
    have d : height n < F.h s := by unfold height; omega
    exact (Nat.pow_lt_pow_right (by decide : 1<2) d).not_ge ((Nat.le_succ_of_le h).trans x)
  have h := IslandPortGateDest.highSide l f
  rw [show height n=height n-1+1 by omega,pow_succ] at h
  exact mem_Ioc.mpr ⟨show 2^(height n-1)<F.v s by omega,l.2.1⟩

theorem bound (a : 5000≤n) (S : Finset ℕ) (D : ℕ → Data n) (j r k : Fin (n+1)) :
    (S.biUnion fun i => (slice (D i) j r k).image Prod.snd).card ≤ 2^(height n-1) := by
  apply (card_le_card (biUnion_subset.mpr (fun i _ => inside a (D i) j r k))).trans
  rw [Nat.card_Ioc]
  have m := size a
  have e : 2^height n = 2^(height n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

theorem compatible (a : 5000≤n) :
    2^(97*height n/100)*(2^(n/4)+1) ≤ 2^(height n-1) := by
  have m := size a
  have p : 2^(n/4)+1 ≤ 2^(n/4+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (n/4)
    omega
  apply (Nat.mul_le_mul_left _ p).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateCapacity.size, #[`Nat.pow_le_pow_left]),
      (`ForestLateCapacity.inside, #[`StripTriGraph.ok,`StripGateDual.edgeOf,`IslandPortGateDest.highSide]),
      (`ForestLateCapacity.bound, #[`ForestLateCapacity.inside,`Nat.card_Ioc]),
      (`ForestLateCapacity.compatible, #[`ForestLateCapacity.size,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateCapacity
