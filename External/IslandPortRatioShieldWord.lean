-- Lean 4.30.0-rc2. One word, all tables, columns, arms, suffixes and allowed Shield multipliers.
import IslandPortRatioShieldCap
import StripPoolShieldCap
namespace IslandPortRatioShieldWord
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripNearTest
open IslandPortRatioShieldFold StripPoolPhase Finset Classical StripPoolCharge
open IslandPortRatioAbsoluteHit IslandPortRatioAbsoluteApart StripPoolShieldCap
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord
noncomputable section
variable {n x B : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
def cost (n : ℕ) := 2*(n+1)*((depth n+M n+1)*2)
theorem small (a : 2^128≤n) : cost n ≤ 2^(6*height n/10000) := by
  have b : n+1≤height n/20000 := by
    unfold height
    rw [Nat.le_div_iff_mul_le (by decide : 0<20000),Nat.le_div_iff_mul_le (by decide : 0<10)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 100≤n by omega)
    ring_nf;omega
  have c : n+1≤2^(height n/20000) := b.trans Nat.lt_two_pow_self.le
  have d := (slack a).1
  have e : 2*((depth n+M n+1)*2)≤2*2^speed n := by unfold horizon at d;omega
  unfold cost
  rw [mul_comm 2 (n+1),mul_assoc]
  apply (Nat.mul_le_mul c e).trans
  rw [←pow_succ',←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold speed
  have := (StripPoolRates.room a).1
  omega
theorem word (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (b : E.Nonempty) (X : x∈W)
    (S : Finset ℕ) (box : ∀ s∈S,B≤s ∧ s<2*B)
    (h : ∀ s∈S,∃ z,Realized f r E x z ∧ Seen n {s} z)
    (d : ∀ s∈S,∀ v∈S,s≠v → ¬Close (K n) s v) :
    S.card≤cost n := by
  obtain ⟨i,I⟩ := b
  let z := fun j : Bool × Fin (n+1) => out (atRow (F f i) (r x i)) j.2 j.1
  let T := fun j => S.filter fun s => Seen n {s} (z j)
  have c (j) : (T j).card≤(depth n+M n+1)*2 := by
    have u : Realized f r E x (z j) := ⟨i,I,j.2,j.1,rfl⟩
    have t : T j⊆S := filter_subset _ _
    apply IslandPortRatioShieldCap.cap a (shellOf a p g X u) _ (fun s H => box s (t H)) _
      (fun s A v D => d s (t A) v (t D))
    intro s A
    obtain ⟨y,o,L,o0,k,b,l,w⟩ := (mem_filter.mp A).2
    exact ⟨_,_,y,o,k,l,L,o0,b,(mem_singleton.mp w).symm,rfl,rfl⟩
  have u : S⊆univ.biUnion T := by
    intro s H
    obtain ⟨_,⟨k,J,j,b,rfl⟩,w⟩ := h s H
    rw [←(g x X).2 i I k J j b] at w
    exact mem_biUnion.mpr ⟨(b,j),mem_univ _,mem_filter.mpr ⟨H,w⟩⟩
  apply ((card_le_card u).trans card_biUnion_le).trans
  apply (sum_le_sum (fun j _ => c j)).trans
  simp [cost]
#print axioms small
#print axioms word
end
end IslandPortRatioShieldWord
