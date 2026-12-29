import StripBucketMatrix
import GuardDualShift

namespace ForestBucketOrder
open GuardDualTable GuardDualSync GuardDualStrip GuardDualShift GuardDualHalf
open StripBucketMatrix ForestCoreMatrix ForestDualGate ForestGateFamily
open GateTest Finset Classical Filter StripGateDual
variable {n : ℕ}

theorem deep {D : Data n} (a : 2^128≤n) (d : Ok D) (c : Clean D) : Deep D := by
  intro j k l
  have J := d.2 j
  have K := d.2 k
  have s : X D j ∈ ForestCoreFilter.clean both (D.h j) :=
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨J.2.1,J.2.1⟩,fun v => c j (mem_union_left _ v)⟩
  have e : prefixAt (X D j) (D.h k) = X D k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  apply ForestCoreFilter.inside s J.1 (by omega) K.1 l
  exact ⟨J.2.1,by rw [e];exact K.2.1,_,_,J.2.2.1,by rw [e];exact K.2.2.2.1⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Ordered S D ∧
      (∀ i∈S, Clean (D i)) ∧ 2^bits n < (S.card+1)*2^(extraFee n+fee n+1) := by
  apply ((StripBucketMatrix.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,m,d,r⟩,a⟩
  obtain ⟨V,h,g,z⟩ := ForestCoreGrid.trim m
  obtain ⟨U,t,p,b⟩ := parity V D
  refine ⟨U,D,⟨⟨⟨fun i v => g.1.1 _ (t v),fun i v k w => g.1.2.1 _ (t v) _ (t w),
    fun i v k w => g.1.2.2 _ (t v) _ (t w)⟩,fun i v k w => g.2 _ (t v) _ (t w)⟩,
    fun i v => deep a (g.1.1 _ (t v)) (d i (h (t v))),
    fun i v k w l => shrink a g (t v) (t w) l (b i v k w)⟩,
    fun i v => d i (h (t v)),r.trans_le ?_⟩
  rw [pow_succ',← mul_assoc,pow_add,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [add_mul,one_mul,add_mul]
  exact Nat.add_le_add (z.trans (Nat.mul_le_mul_right _ p))
    (by have := Nat.two_pow_pos (extraFee n);omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBucketOrder.deep, #[`ForestCoreFilter.inside, `StripBucketMatrix.Clean]),
      (`ForestBucketOrder.forced, #[`StripBucketMatrix.forced, `ForestCoreGrid.trim,
        `GuardDualHalf.parity, `GuardDualHalf.shrink, `ForestBucketOrder.deep])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestBucketOrder
