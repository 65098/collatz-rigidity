-- Lean 4.30.0-rc2. Variable numbers of terminal odd steps. No rounding of real logs.
import GuardLinkOrbitCover
namespace GuardLinkOrbitBits
open ForestGateFamily StripPoolAfter StripPreSpan GuardLinkOrbitTail GuardLinkOrbitCover
open CrossScale Clock24 Finset
variable {n j x z d : ℕ}
def Valid (n j : ℕ) := height n/850≤j ∧ j≤height n/780
def bits (n j : ℕ) := 780*j-g n+6
def extra (n j : ℕ) := height n-779*j+1
def slice (n j x d : ℕ) := x/2^(d-bits n j)%2^bits n j

theorem powers (j : ℕ) : 2^(779*j)≤3^(492*j) ∧ 3^(492*j)≤2^(780*j) := by
  constructor
  · rw [show 779*j=19*(41*j) by ring,show 492*j=12*(41*j) by ring,pow_mul 2 19,pow_mul 3 12]
    exact Nat.pow_le_pow_left (by decide : 2^19≤3^12) (41*j)
  rw [show 780*j=65*(12*j) by ring,show 492*j=41*(12*j) by ring,pow_mul 3 41,pow_mul 2 65]
  exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) (12*j)

theorem price (a : 2^128≤n) (s : Valid n j) :
    3^(492*j)+2^bits n j*(492*j)≤2^bits n j*(tol n-1) ∧
    2^height n<3^(492*j)*2^extra n j := by
  obtain ⟨l,u⟩ := s
  have r := (StripPoolRates.room a).1
  constructor
  · have v : 2^(780*j)=2^bits n j*2^(g n-6) := by
      rw [←pow_add,show bits n j+(g n-6)=780*j by unfold bits g;omega]
    have c : 2^20*(g n-26+1)≤2^(g n-6) := by
      apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=g n-26))).trans
      rw [←pow_add,show 20+(g n-26)=g n-6 by unfold g;omega]
    have w : tol n=2^(g n-6)*8 := by
      rw [tol,show g n-3=g n-6+3 by unfold g;omega,pow_add];rfl
    apply (Nat.add_le_add_right ((powers j).2.trans_eq v) _).trans
    rw [←mul_add]
    apply Nat.mul_le_mul_left
    have : g n=height n/200 := rfl
    omega
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (powers j).1)
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold extra;omega)

theorem read (a : 2^128≤n) (s : Valid n j) (L : Tail n (492*j) x z d) :
    bits n j≤d ∧ block (bits n j) x d=slice n j x d := by
  have r := (StripPoolRates.room a).1
  obtain ⟨l,u⟩ := s
  have p : 0<d := by have := ForestGateFiber.oddCount x d;have := L.2;omega
  have y : 2^height n<x := L.1.2.2 0 p
  have h : 2^(779*j)≤2^d := by
    apply Nat.le_of_mul_le_mul_right _ ((Nat.two_pow_pos _).trans y)
    exact (Nat.mul_le_mul_right _ (powers j).1).trans
      ((GuardPackSpace.line L.1 L.2).1.trans (Nat.mul_le_mul_left _ (L.1.2.1.trans y.le)))
  have b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have e : bits n j≤d := by unfold bits g;omega
  refine ⟨e,?_⟩
  unfold block label slice
  conv_lhs => arg 1;arg 2;rw [show d=bits n j+(d-bits n j) by omega,pow_add]
  rw [Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

theorem budget (a : 2^128≤n) (s : Valid n j) {W : Finset ℕ} {X D Z : ℕ → ℕ}
    (L : ∀ i∈W,Tail n (492*j) (X i) (Z i) (D i))
    (h : ∀ i∈W,∀ y∈W,i≠y → Strong n (Z i) (Z y)) :
    W.card ≤ (W.image (fun i => slice n j (X i) (D i))).card*2^extra n j := by
  have t := cover L h (price a s).1 (price a s).2
  rwa [image_congr (show ∀ i∈W,block (bits n j) (X i) (D i)=slice n j (X i) (D i)
    from fun i I => (read a s (L i I)).2)] at t
#print axioms budget
end GuardLinkOrbitBits
