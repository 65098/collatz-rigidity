-- Lean 4.30.0-rc2. Fixed resolution works simultaneously for all 64..1024.
import IslandPortFrameCost
import DepthEntropy
namespace IslandPortFixed
open DepthPacking DepthEntropy IslandPortFrameCost IslandPortSubgrid Filter GateTest Classical
noncomputable section
set_option exponentiation.threshold 1200

theorem poly {h B L : ℕ} (l : 2^1024≤h) (a : h≤128*L*B) (r : L≤1024) :
    256*(h+1)^2≤2^(4*B) := by
  have m : 128≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr (by omega)
  have w := (StripSpan.cubic _ m).trans (Nat.log2_self_le (by omega))
  have z := Nat.pow_le_pow_right (by omega : 0<h.log2+1) (by decide : 1≤3)
  rw [pow_one] at z
  have c := a.trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 128 r))
  have t := Nat.lt_log2_self (n:=h)
  apply (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left t 2)).trans
  rw [show 256=2^8 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fixed {h L B : ℕ} {D : ℕ → ℕ} {S : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (l : 2^1024≤h) (p : 64≤L) (r : L≤1024)
    (g : Grid h L B D S I J) (q : need h L B D S I J) :
    Costly L B (2^((L-32)*B)) D S I J := by
  intro Y v
  have w (x : ℕ) : ∃ z : ℕ → ℝ, x∈S → z∈Y ∧ ∀ d<B,
      IslandPortMulti.val D I J x d ∈ Set.Ico (z d) (z d+1/2^L) := by
    by_cases t : x∈S
    · obtain ⟨z,u⟩ := v x t
      exact ⟨z,fun _ => u⟩
    exact ⟨0,fun a => (t a).elim⟩
  choose f m using w
  have e := q Y f (fun x t => (m x t).1) (fun x t => (m x t).2)
  by_contra! b
  have y : 198144*L≤2^28 := by omega
  have u := Nat.mul_le_mul (Nat.mul_le_mul (poly l g.2.1 r) b) (Nat.pow_le_pow_left y B)
  apply e.not_ge
  exact u.trans_eq (by
    rw [← pow_mul,← pow_add,← pow_add,Nat.sub_mul,show 4*B+(L*B-32*B)+28*B=B*L by
      have := Nat.mul_le_mul_right B p
      rw [mul_comm B L];omega])

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧
        Costly L B (2^((L-32)*B)) D S I J ∧ Costly L B (2^(h/256)) D S I J := by
  apply ((DepthPool.often bad).and_eventually (eventually_ge_atTop (2^1024))).mono
  rintro h ⟨u,l⟩ L p r
  obtain ⟨_,_,w⟩ := DepthScale.scale l
  have a : L≤DepthScale.width h := by unfold DepthScale.width;omega
  obtain ⟨n,E,T,A,C,f⟩ := DepthPacking.build (L:=L) (by omega) (by omega) (by omega) (a.trans w) u
  obtain ⟨B,D,S,I,J,g,_,q⟩ := extract f (by omega) (by omega)
  have c := fixed l p r g q
  refine ⟨B,D,S,I,J,g,c,fun Y v => lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ?_) (c Y v)⟩
  have t := g.2.1
  rw [mul_assoc] at t
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right B p
  omega
#print axioms forced
end
end IslandPortFixed
