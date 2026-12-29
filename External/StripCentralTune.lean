-- Lean 4.30.0-rc2. Independent module.
import StripCentralRate
namespace StripCentralTune
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralSeed StripCentralExact StripCentralJoin StripCentralRate
variable {x P l v : ℕ}

theorem liftOdd (_p : 0<z) (u : z%3≠0) (h : 1≤P) (w : P+4≤k) :
    ∃ x t, Rise P z x 1 t ∧ k≤t ∧ t≤k+3 ∧ 2*z≤x ∧ 3*x+1=2^t*z := by
  let g := k-4
  have hy : 2^g*z%3≠0 := by
    intro e
    rcases (Nat.prime_three.dvd_mul).mp (Nat.dvd_of_mod_eq_zero e) with a|b
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow a)
    exact u (Nat.mod_eq_zero_of_dvd b)
  obtain ⟨y,x,_,lo,hi,o,m,t⟩ := StripPoolExtend.choose _ 0 hy (by decide)
  rw [←mul_assoc,←pow_add] at t
  let d := y+g
  have e : k≤d := by unfold d g;omega
  have ep : 0<d := by omega
  have a : 2^P*z≤x := by
    have r := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) (show P+2≤d by omega))
    change _≤2^(y+g)*z at r
    rw [pow_add 2 P 2] at r
    linarith only [t,r,show 0<2^P*z by positivity]
  have q : 2*z≤x := (Nat.mul_le_mul_right z (by simpa using Nat.pow_le_pow_right (by decide : 0<2) h : 2≤2^P)).trans a
  have c : 3*x+1=2^d*z := t
  obtain ⟨j,E⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  rw [E] at c
  obtain ⟨r,b,_,s⟩ := front o c
  have i : d≤k+3 := by unfold d g;omega
  refine ⟨x,d,?_,e,i,q,t⟩
  rw [E]
  refine ⟨m,o,r,b,?_,?_⟩
  · intro l L
    rcases Nat.eq_zero_or_pos l with rfl|l0
    · simpa [run] using q
    exact s l l0 L
  intro l L d0
  rcases Nat.eq_zero_or_pos l with rfl|l0
  · simpa [run] using a
  have mon (f u : ℕ) (le : f≤u) : odds x f≤odds x u := by
    induction u with
    | zero => simp [show f=0 by omega]
    | succ u ih =>
      rcases eq_or_lt_of_le le with eq|lt
      · rw [eq]
      rw [odds];exact (ih (by omega)).trans (Nat.le_add_right ..)
  have hl := mon 1 l l0
  have hx := mon (l+1) (j+1) (by omega)
  rw [odds,d0] at hx
  rw [odds,run,o] at hl
  omega

theorem extend (p : 0<z) (u : z%3≠0) (h : 1≤P) (w : P+4≤k) :
    ∃ x t, Rise P z x 1 t ∧ k≤t ∧ t≤k+3 ∧ 2*z≤x := by
  obtain ⟨x,t,g,l,r,a,_⟩ := liftOdd p u h w
  exact ⟨x,t,g,l,r,a⟩

theorem tune (b0 : 200≤b) (r : Available b n q) (p : 0<z) (u : z%3≠0)
    (h : 1≤P) (a : 2≤A) (l0 : 0<l) (w : A≤2^l) (e : b+3*A≤2^(5*v))
    (j : 2*A+budget b n q P l v+P+2≤k) :
    ∃ x t,Rise P z x A t ∧ k≤t ∧ t≤k+3 := by
  obtain ⟨y,t,g,_,d⟩ := paid b0 r p u h (by omega : 0<A-1) v l0 (by omega) (by omega)
  have tp : 0<t := by
    by_contra! o
    have r := g.2.2.2.1
    rw [Nat.eq_zero_of_le_zero o,odds] at r;omega
  have m : 2*z≤y := by simpa [run] using g.2.2.2.2.1 0 tp
  obtain ⟨x,t',g',lo,hi,_⟩ := extend (z:=y) (by omega) g.1 h (by omega : P+4≤k-t)
  have c := compose g g' (by omega)
  rw [Nat.add_sub_cancel' (by omega : 1≤A)] at c
  exact ⟨x,t'+t,c,by omega,by omega⟩
#print axioms tune
#print axioms extend
end
end StripCentralTune
