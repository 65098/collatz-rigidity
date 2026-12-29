-- Lean 4.30.0-rc2. One arbitrary, possibly very long, real path per distinct hidden word.
import StripPoolWindows
import IslandPortRatioAbsoluteApart
namespace StripPoolWords
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolQuadratic StripPoolWindows StripPoolShieldJoint
open ForestPoolPairs ForestHiddenPrefix StripPoolBlind GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioAbsoluteHit IslandPortRatioAbsoluteApart
variable {W E V U : Finset ℕ} {X Z T P J F0 : ℕ → ℕ} {f : ℕ → Sample n} {r0 : ℕ → ℕ → ℕ}

theorem data (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (m : ∀ x∈V,Realized f r0 E x (Z x)) :
    (∀ x∈V,Z x∈shell n) ∧
    (∀ x∈V,∀ y∈V,x≠y → Shield n (Z x) (Z y)) := by
  refine ⟨fun x v => shellOf a p g (b v) (m x v),?_⟩
  intro x v y u ne
  obtain ⟨i,l,j,k,w⟩ := m x v
  obtain ⟨i',l',j',k',w'⟩ := m y u
  rw [←w,←w']
  have h := (g x (b v)).1 i l
  have h' := (g y (b u)).1 i' l'
  exact (c x (b v) y (b u) ne i l i' l' _ h.1 _ h'.1 h.2.1 h'.2.1 j k).1 j' k'

theorem arithmetic (a : 2^128≤n) :
    GuardLinkTopWindow.K n+8*GuardLinkTopWindow.K n*(4*height n+2)≤2^(996*height n/1000) := by
  have h := (StripPoolRates.room a).1
  have l : 32*height n+17 ≤ 2^(height n/2000) := by
    have j : 2^20*(height n/2000-20+1)≤2^(height n/2000) := by
      have r := Nat.lt_two_pow_self (n:=height n/2000-20)
      exact (Nat.mul_le_mul_left (2^20) r).trans (by rw [←pow_add,Nat.add_sub_of_le (by omega)])
    omega
  rw [show GuardLinkTopWindow.K n+8*GuardLinkTopWindow.K n*(4*height n+2)=
    GuardLinkTopWindow.K n*(32*height n+17) by ring]
  apply (Nat.mul_le_mul_left _ l).trans
  unfold GuardLinkTopWindow.K StripPreSpan.g
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slots (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (m : ∀ x∈V,Realized f r0 E x (Z x))
    (L : ∀ i∈V,Landing (2^height n) (X i) (Z i) (T i))
    (H : ∀ i∈V,odds (X i) (T i)≤2^(3*height n))
    (d : ∀ i∈V,F0 i∈U) (w : ∀ v∈U,Aligned n (cell V F0 v) X T P J) :
    (∑ v∈U,(cell V F0 v).card^2) ≤ 2^(996*height n/1000) ∧
    V.card^2 ≤ U.card*2^(996*height n/1000) := by
  obtain ⟨z,g0⟩ := data a p c g b m
  have k : 1<GuardLinkTopWindow.K n := by
    have := (StripPoolRates.room a).1
    unfold GuardLinkTopWindow.K StripPreSpan.g
    exact one_lt_pow₀ (by decide) (by omega)
  have v := ForestOrbitPack.pack (b:=0) V Z z g0 (Nat.zero_le _) (by simpa using k)
  simp only [zero_add,mul_one] at v
  have h : (∑ i∈V,odds (X i) (T i))≤2^(4*height n) := by
    apply (sum_le_card_nsmul _ _ _ H).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ v).trans
    unfold GuardLinkTopWindow.K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u := (Nat.add_le_add_right v (8*GuardLinkTopWindow.K n*(4*height n+2))).trans (arithmetic a)
  have q := StripPoolWindows.total a z g0 L h d w
  exact ⟨q.1.trans u,q.2.trans (Nat.mul_le_mul_left _ u)⟩

theorem many (a : 2^128≤n) (h : 2^(87*height n/100)<V.card)
    (e : V.card^2≤U.card*2^(996*height n/1000)) :
    2^(743*height n/1000)<U.card := by
  have := (StripPoolRates.room a).1
  by_contra! l
  have g := (Nat.pow_le_pow_left h.le 2).trans (e.trans (Nat.mul_le_mul_right _ l))
  rw [←pow_mul,←pow_add] at g
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  omega

#print axioms slots
#print axioms many
end
end StripPoolWords
