-- Lean 4.30.0-rc2. Adapted from ForestJointSafe.select.
import IslandPortRatioAnchor
namespace IslandPortRatioAnchorSelect
open ForestJointSafe IslandPortRatioPoolMatch IslandPortRatioPeak
open ForestGateFamily ForestPoolPairs ForestHiddenBlock ForestHiddenPrefix
open StripPoolSample StripPoolPolicy StripPoolBlind IslandPortRatioHiddenList
open GuardLinkWordTight GuardLinkWordBand GuardLinkPoolPhase IslandPortRatioPoolWord
open GuardDualSlope StripPoolAfter StripNearTest IslandPortRatioPalette IslandPortRatioOrdered
open Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ}


def Lift (f : ℕ → Sample n) (E : Finset ℕ) (L : ℕ) :=
  ∀ i∈E, ∀ j, (n+1)^6+L≤(row (F f i)).h j

theorem slopeLift (h : 2^128≤n) {P : Pair n} (p : real P) {L : ℕ}
    (u : ∀ j,(n+1)^6+L≤(row P).h j) (j : Fin (n+1)) (b : Bool) :
    (a P j b:ℤ)*2^(cut n+L)≤m P j b := by
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<2^height n by positivity)
  rw [mul_assoc,←pow_add]
  have t := u j
  have r := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide)
    (show cut n+L+height n≤(row P).h j by unfold cut height at *;omega)
  exact (mul_le_mul_of_nonneg_left r (by unfold a IslandPortRatioRelay.mult;split <;> positivity)).trans
    (scales h p (j,b)).2

theorem select (h : 2^128≤n) {f : ℕ → Sample n} {E Z T : Finset ℕ} {d R L : ℕ} (up : Lift f E L)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (ne : E.Nonempty) (s : ∀ x∈T, Safe f E Z x) (l : d+1≤cut n+L)
    (u : 2^((d+2-L)*(E.card-1))*R<T.card) : ∃ W⊆T,R<W.card ∧ Joint f E Z W d := by
  unfold Safe at s
  choose! r t g using s
  obtain ⟨o,v⟩ := ne
  let A := fun i x => delta (F f i) (F f o) (r x i) (r x o)
  have bound : ∀ i∈E,∀ x∈T, |A i x|<(2:ℤ)^cut n := by
    intro i b x w
    exact window (((t x w).1 i b).2.1.trans ((t x w).1 o v).2.1.symm)
  obtain ⟨W,w,c,a0⟩ := IslandPortRatioAnchor.thin E T A v (by intro x _;unfold A delta;ring) bound l u
  refine ⟨W,w,c,r,fun x e => ⟨t x (w e),g x (w e)⟩,?_⟩
  intro i b q e x X y Y j z
  have tx := t x (w X)
  have ty := t y (w Y)
  have U := line (p i b) (p q e) (k i b q e) (tx.1 i b).1 (ty.1 i b).1
    (tx.1 q e).1 (ty.1 q e).1 (tx.2 i b q e j z) (ty.2 i b q e j z)
  have eq (x) : delta (F f i) (F f q) (r x i) (r x q)=A i x-A q x := by
    unfold A delta;ring
  have AP : 0<(a (F f i) j z:ℤ) := by unfold a IslandPortRatioRelay.mult;split <;> positivity
  dsimp only
  rw [U,eq x,eq y,abs_mul,abs_of_pos AP,mul_left_comm]
  exact (mul_lt_mul_of_pos_left (a0 i b q e x X y Y) AP).trans_le (slopeLift h (p i b) (up i b) j z)


theorem automatic {f : ℕ → Sample n} {E : Finset ℕ} (p : ∀ i∈E,real (F f i)) :
    Lift f E 1 := by
  intro i e j
  have u := p i e
  have g := u.1.2.2.2.2.2.2.1 (F f i).v u.2.2
  exact (g.2.2.1.1.2 j).1.1

#print axioms select
#print axioms automatic
end
end IslandPortRatioAnchorSelect
