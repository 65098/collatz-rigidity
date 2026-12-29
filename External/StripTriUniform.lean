-- Lean 4.30.0-rc2. Preserve the original matrix bound while deleting a
-- summable source list. The trims here follow ForestBucketOrder and ForestBucketGrid.
import StripTriSelect
namespace StripTriUniform
open GuardDualTable GuardDualSync GuardDualStrip GuardDualShift GuardDualHalf
open ForestDualGate StripTriMatrix StripTriGraph StripBucketJoint
open GateTest Finset Classical Filter
variable (reject : ℕ → Finset ℕ) (paid : Summable (StripGateClock.scaled reject))
theorem liftClean {n} {D : Data n} (c : Clean reject D) : StripBucketMatrix.Clean D :=
  fun j v => c j (mem_union_left _ v)

include paid in
theorem ordered (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Ordered S D ∧
      (∀ i∈S, Clean reject (D i)) ∧ 2^bits n < (S.card+1)*2^(extraFee n+fee n+1) := by
  apply ((StripTriMatrix.forced reject paid bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,m,d,r⟩,a⟩
  obtain ⟨V,h,g,z⟩ := ForestCoreGrid.trim m
  obtain ⟨U,t,p,b⟩ := parity V D
  refine ⟨U,D,⟨⟨⟨fun i v => g.1.1 _ (t v),fun i v k w => g.1.2.1 _ (t v) _ (t w),
    fun i v k w => g.1.2.2 _ (t v) _ (t w)⟩,fun i v k w => g.2 _ (t v) _ (t w)⟩,
    fun i v => ForestBucketOrder.deep a (g.1.1 _ (t v)) (liftClean reject (d i (h (t v)))),
    fun i v k w l => shrink a g (t v) (t w) l (b i v k w)⟩,
    fun i v => d i (h (t v)),r.trans_le ?_⟩
  rw [pow_succ',← mul_assoc,pow_add,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [add_mul,one_mul,add_mul]
  exact Nat.add_le_add (z.trans (Nat.mul_le_mul_right _ p))
    (by have := Nat.two_pow_pos (extraFee n);omega)


include paid in
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Large S D ∧
      ∀ i∈S, ∀ j, X (D i) j ∉ reject ((D i).h j) := by
  apply ((ordered reject paid bad).and_eventually (eventually_ge_atTop 5000)).mono
  rintro n ⟨⟨S,D,g,c,r⟩,a⟩
  obtain ⟨U,t,o,b,v⟩ := ForestBucketCarry.trim a g
  refine ⟨U,D,⟨⟨o,fun i w j k l => (own a (g.1.1.1 i (t w))
    (liftClean reject (c i (t w))) l).2,b⟩,r.trans_le ?_⟩,
    fun i w j e => c i (t w) j (mem_union_right _ e)⟩
  rw [pow_add 2 (3*(n+1)),← mul_assoc,add_mul U.card,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add v (Nat.two_pow_pos _))
#print axioms ordered
#print axioms forced
end StripTriUniform
