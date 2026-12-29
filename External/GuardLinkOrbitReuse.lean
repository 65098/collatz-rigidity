-- Lean 4.30.0-rc2. Across all histories the same endpoint gives only two possible blocks.
import GuardLinkOrbitRows
namespace GuardLinkOrbitReuse
open ForestGateFamily StripPreSpan GuardLinkOrbitTail GuardLinkOrbitCover GuardLinkOrbitBits
open Finset
variable {n j x z d : ℕ}
def center (n j z : ℕ) := 2^bits n j*z/3^(492*j)
def menu (n j z : ℕ) := ({center n j z%2^bits n j,(center n j z-1)%2^bits n j} : Finset ℕ)
theorem small (a : 2^128≤n) (s : Valid n j) :
    2^bits n j*(492*j)<3^(492*j) := by
  obtain ⟨l,u⟩ := s
  have h := (StripPoolRates.room a).1
  have w : 2^20*(height n/300-20+1)≤2^(height n/300) := by
    apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=height n/300-20))).trans
    rw [←pow_add,show 20+(height n/300-20)=height n/300 by omega]
  apply lt_of_lt_of_le _ (powers j).1
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show 492*j<2^(height n/300) by omega)
    (Nat.two_pow_pos _))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold bits g;omega)
theorem two (a : 2^128≤n) (s : Valid n j) (L : Tail n (492*j) x z d) :
    slice n j x d∈menu n j z := by
  have q := small a s
  obtain ⟨l,u⟩ := interval L (bits n j)
  have h : label (bits n j) x d ≤ center n j z := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<3^(492*j))).mpr
    rwa [mul_comm]
  have t : center n j z < label (bits n j) x d+2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3^(492*j))).mpr
    linarith only [q,u]
  rw [←(read a s L).2,block,menu,mem_insert,mem_singleton]
  rcases show label (bits n j) x d=center n j z ∨ label (bits n j) x d=center n j z-1 by omega with e|e
  · left;rw [e]
  right;rw [e]

open StripPoolShieldJoint ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint GuardLinkOrbitRows
theorem reuse {f : ℕ → Sample n} {E : Finset ℕ} {r : ℕ → ℕ} {y m v w : ℕ}
    (a : 2^128≤n) (s : GuardLinkOrbitBits.Valid n j)
    (p : ∀ i∈E,real (F f i)) (g : RowsAt f y E r) (h : m∈E) (k : v∈E)
    {l : Fin (n+1)} {b : Bool}
    (u : Reads (atRow (F f m) (r m)) l b j w) :
    w∈menu n j (out (atRow (F f v) (r v)) l b) := by
  obtain ⟨X,D,L,rfl⟩ := parse a (info (p m h) (g.1 m h).1 l).1 u
  rw [g.2 v k m h l b]
  exact two a s L
#print axioms reuse
end GuardLinkOrbitReuse
