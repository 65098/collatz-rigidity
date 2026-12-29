-- Lean 4.30.0-rc2. One changing comparison orders every compatible historical gap.
import StripPoolHeight
namespace StripPoolLex
open ForestGateFamily ForestPoolPairs GuardLinkPoolPhase GuardLinkJump GuardLinkJumpSafe
open GuardLinkJumpChain GuardLinkJumpBox GuardLinkQuietOrder StripTriStamp
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay GuardLinkWordBand
open Finset Classical
noncomputable section
variable {n d w O T : ℕ} {P Q R : Pair n} {x y X Y : ℕ} {i j : Arm n} {z t u : ℤ}
open StripPoolHeight
def signAt (s : Slot) (x : ℤ) := s.A*x<s.M*s.Y
theorem transfer {s r : Slot} {a b : ℤ} (rel : ratio s r a b) (p : 0<a) (q : 0<b)
    (chg : jump s z t)
    (both : ∀ k : ℤ, k=z ∨ k=t → jump s k u → jump r k u → b*r.Y=a*s.Y) :
    signAt r u ↔ a*s.Y<b*r.Y ∨ (a*s.Y=b*r.Y ∧ signAt s u) := by
  rcases lt_trichotomy (a*s.Y) (b*r.Y) with L|E|G
  · have low : ∃ k, (k=z ∨ k=t) ∧ signAt s k := by
      rcases chg with h|h
      · exact ⟨t,Or.inr rfl,h.1⟩
      exact ⟨z,Or.inl rfl,h.1⟩
    obtain ⟨k,K,S⟩ := low
    have down := ForestQuietThreshold.push rel p q L.le
    refine iff_of_true ?_ (Or.inl L)
    by_contra F
    exact L.ne (both k K (Or.inr ⟨S,le_of_not_gt fun f => F (down _ f)⟩)
      (Or.inr ⟨down _ S,le_of_not_gt F⟩)).symm
  · rw [E]
    simp only [lt_self_iff_false, true_and, false_or]
    exact (GuardLinkQuietOrder.lock rel p q E.symm u).symm
  have high : ∃ k,(k=z ∨ k=t) ∧ s.M*s.Y≤s.A*k := by
    rcases chg with h|h
    · exact ⟨z,Or.inl rfl,h.2⟩
    exact ⟨t,Or.inr rfl,h.2⟩
  obtain ⟨k,K,S⟩ := high
  have back := ForestQuietThreshold.push (show ratio r s b a from rel.symm) q p G.le
  refine iff_of_false ?_ (by omega)
  intro F
  exact G.ne (both k K (Or.inl ⟨back _ F,S⟩)
    (Or.inl ⟨F,le_of_not_gt fun f => S.not_gt (back _ f)⟩))

def cell (P : Pair n) (x y : ℕ) (i : Arm n) := slot P x y i.1 i.2
def hot (P : Pair n) (x y : ℕ) (i : Arm n) :=
  ∃ z t, Gap P x y z ∧ Gap P x y t ∧ jump (cell P x y i) z t
def score (P : Pair n) (O T w : ℕ) (i j : Arm n) (x : ℕ) :=
  weight P O T w i * (value P j.1 j.2 x:ℤ) - weight P O T w j * (value P i.1 i.2 x:ℤ)

theorem universal (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (hi : Room P i (3*w)) (hj : Room P j (3*w))
    (b : Box P O T w i) (c : Box P O T w j) (A : hot P x y i)
    (g : Gap P x y u) :
    signAt (cell P x y j) u ↔ score P O T w i j y<score P O T w i j x ∨
      (score P O T w i j x=score P O T w i j y ∧ signAt (cell P x y i) u) := by
  obtain ⟨z,t,Z,T0,h⟩ := A
  have r := GuardLinkJumpBox.same b c x y
  have U := factor b x y
  have V := factor c x y
  have m : min (weight P O T w j) (weight P O T w i) ≤ (2:ℤ)^(3*w)*radix n :=
    (min_le_left ..).trans (V.2.1.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1≤radix n from Nat.two_pow_pos _))))
  have e := transfer (u:=u) r V.1 U.1 h (by
    intro k K a e
    have z0 : Gap P x y k := by rcases K with rfl|rfl;exact Z;exact T0
    exact (sync a r V.1 U.1 (by positivity) (tightGap a0 p s v hi z0 g)
      (tightGap a0 p s v hj z0 g) m).mp e)
  unfold cell
  rw [e]
  simp only [score,slot,mul_sub]
  apply or_congr
  · constructor <;> intro k <;> linarith only [k]
  apply and_congr _ Iff.rfl
  constructor <;> intro k <;> linarith only [k]
#print axioms transfer
#print axioms universal
end
end StripPoolLex
