-- Lean 4.30.0-rc2. Explicit post-list rectangular tradeoff.
import IslandPortRatioQuietBlock
namespace IslandPortRatioQuietBlockGame
open Finset Classical IslandPortRatioQuietPost ForestGateFamily ForestPoolPairs StripPoolSample
open StripPoolBlind StripPoolAfter StripPoolCharge IslandPortRatioFineJoint
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {E W A B : Finset ℕ}
theorem trade (a : 2^128≤n) (p : ∀ i∈E,real (F f i))
    (c : Complex f E W k) (s : A⊆W) (t : B⊆W)
    (u : 2^(86*height n/100)≤A.card) (v : 2^(86*height n/100)≤B.card)
    (L R : ℕ → Finset ℕ) (J H : ℕ) (budget : J+H+speed n+10≤86*height n/100)
    (l : ∀ x∈A,(L x).card≤2^J) (r : ∀ y∈B,(R y).card≤2^J) :
    ∃ U⊆A,∃ V⊆B,U.card=2^H ∧ 2^(86*height n/100-1)≤V.card ∧
      ∀ x∈U,∀ y∈V,Clear f E (L x) y ∧ Clear f E (R y) x := by
  choose D _ b g using fun Z => IslandPortRatioQuietPost.erase a p c Z
  obtain ⟨Y,i,e⟩ := le_card_iff_exists_subset_card.mp v
  have hh : 2*2^H≤(2:ℕ)^(86*height n/100) := by
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨U,j,V,z,o,w,q⟩ := IslandPortRatioQuietBlock.rect
    (L:=fun x => D (L x)) (R:=fun y => D (R y)) (X:=A) (Y:=Y)
    (fun x m => (b (L x)).trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (l x m))))
    (fun y m => (b (R y)).trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (r y (i m)))))
    (2^H) (by omega)
  refine ⟨U,j,V,z.trans i,o,?_,fun x X y Y0 =>
    ⟨g _ _ (t (i (z Y0))) (q x X y Y0).1,g _ _ (s (j X)) (q x X y Y0).2⟩⟩
  have low : 2^H*(3*(2^J*factor n*2))≤2^(86*height n/100-1) := by
    unfold factor
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (show 3≤2^2 by decide)))
    rw [←pow_add,←pow_succ,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eq : (2:ℕ)^(86*height n/100-1)*2=2^(86*height n/100) := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤86*height n/100)]
  omega
theorem concrete (a : 2^128≤n) :
    85*height n/100+9*height n/1000+speed n+10≤86*height n/100 := by
  have := (IslandPortRatioFine.room a).1
  unfold speed;omega
#print axioms trade
#print axioms concrete
end
end IslandPortRatioQuietBlockGame
