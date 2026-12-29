-- Lean 4.30.0-rc2. One high slice and extra low bits to recover the earlier Sync key.
import IslandPortRatioFutureDecode
namespace IslandPortRatioFuturePrice
open ForestGateFamily GuardDualTable IslandPortRatioFutureScale IslandPortRatioDirectPack
open IslandPortRatioFutureArm IslandPortRatioFutureCode IslandPortRatioFutureRoom
open Finset Classical
variable {n : ℕ}
def delta (n : ℕ) := cut n-GuardLinkMergeArm.cut n
abbrev Rest (n : ℕ) := Fin (2^delta n) × GuardDualSync.Code n ×
  (Fin (n+1) → Bool → Slot n × Slot n × Slot n)
def rest (D : Data n) (t : Times n) : Rest n :=
  (⟨GuardLinkMergeArm.top D % 2^delta n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    (GuardLinkMergeCode.key D t).2)
theorem recover {D G : Data n} {t u : Times n} (w : top D=top G)
    (e : rest D t=rest G u) : GuardLinkMergeCode.key D t=GuardLinkMergeCode.key G u := by
  have p (D : Data n) : GuardLinkMergeArm.top D/2^delta n=top D := by
    unfold GuardLinkMergeArm.top top delta
    rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le
      (show GuardLinkMergeArm.cut n≤cut n by unfold cut GuardLinkMergeArm.cut low GuardLinkMergeArm.low;omega)]
  have b : GuardLinkMergeArm.top D%2^delta n=GuardLinkMergeArm.top G%2^delta n :=
    congrArg (fun x : Rest n => x.1.val) e
  refine Prod.ext (Fin.ext ?_) (congrArg (fun x : Rest n => x.2) e)
  change GuardLinkMergeArm.top D=GuardLinkMergeArm.top G
  have h := Nat.mod_add_div (GuardLinkMergeArm.top D) (2^delta n)
  rw [b,p,w,←p G] at h
  exact h.symm.trans (Nat.mod_add_div ..)
def tax (n : ℕ) := (6*(n+2)+4)*(11*(n+1))
theorem restCost (n : ℕ) : Fintype.card (Rest n)≤2^(delta n+tax n) := by
  let c := 6*(n+2)+4
  have b : 2*M n ≤ 2^c := by
    unfold c M
    rw [pow_add,pow_mul',show (2:ℕ)^4=16 by decide]
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have z : 0<(2^(n+2):ℕ)^6 := by positivity
    omega
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,GuardDualSync.size]
  simp only [Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,GuardDualSync.cost]
  exact algebra (delta n) (M n) c n b
theorem room (a : 2^128≤n) :
    Fintype.card (Key n)*2^(2015*height n/10000)<sizeN n ∧
    Fintype.card (Rest n)*2^(84*height n/1000)≤2^(2015*height n/10000) := by
  have g := (StripPoolRates.room a).1
  have w : 100000*((n+2)^6+1+tax n+5*E n+12)≤100001*(n+1)^6 := by
    have s : 10000000≤n := by omega
    clear a g
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    unfold tax E
    ring_nf;omega
  have j : (n+1)^6≤(n+2)^6 := Nat.pow_le_pow_left (by omega) 6
  have d : tax n≤height n/5000 := by unfold height at *;omega
  constructor
  · apply lt_of_lt_of_le _ (many a)
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (price n))
    rw [←pow_add]
    change 2^(width n+tax n+_)<_
    apply Nat.pow_lt_pow_right (by decide)
    unfold width cut low StripPreSpan.g height at *
    omega
  apply (Nat.mul_le_mul_right _ (restCost n)).trans
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold delta cut low GuardLinkMergeArm.cut GuardLinkMergeArm.low height at *
  omega
#print axioms recover
#print axioms room
end IslandPortRatioFuturePrice
