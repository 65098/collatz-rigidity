-- Lean 4.30.0-rc2. Exact congruence kernels and full paired trichotomy in the integer model.
import IslandPortRatioQuietControlScale
import ForestRatioCoprime
namespace IslandPortRatioQuietControlGrid
open Finset Classical IslandPortRatioQuietControl ForestGateFamily GuardLinkJumpBox StripTriStamp
open ForestPoolPairs GuardLinkQuietDen IslandPortRatioQuietControlScale
noncomputable section
variable {n : ℕ}
def val (P : Pair n) (i j : Arm n) (x : ℕ) :=
  error (radix n) (fun t => den P t i) (den P i) j x
theorem exactMod (P : Pair n) (i j : Arm n) (x y : ℕ) :
    val P i j x=val P i j y ↔ den P i j ∣ (x:ℤ)-y := by
  have R : (radix n:ℤ)≠0 := by unfold radix;positivity
  unfold val error
  rw [mul_right_inj' R,Int.emod_eq_emod_iff_emod_sub_eq_zero,←mul_sub]
  exact ⟨fun e => (ForestRatioCoprime.cop P j i).dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero e),
    fun h => Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h _)⟩
theorem grid (a : 2^128≤n) (k : ℕ) (P : Pair n) (i : Arm n) {m : ℕ}
    (s : m+4*(n+1)+1≤height n-k-height n/1000) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ 2^m≤A.card ∧ 2^m≤B.card ∧
      (∀ x∈A∪B,radix n*x≤2^(height n-k)) ∧
      ∀ j : Arm n,(∀ x∈A∪B,∀ y∈A∪B,|val P i j x-val P i j y|<den P i j) ∧
       ((∀ x∈A,∀ y∈B,val P i j x<val P i j y) ∨
        (∀ x∈A,∀ y∈B,val P i j y<val P i j x) ∨
        (∀ x∈A,∀ y∈B,val P i j x=val P i j y)) := by
  obtain ⟨W,w,t,b⟩ := control a k P i
  let M := 2^(m+4*(n+1))
  have z : M+M≤W.card := by
    unfold M
    rw [←mul_two,←pow_succ]
    exact (Nat.pow_le_pow_right (by decide) s).trans w
  obtain ⟨X,h,e⟩ := le_card_iff_exists_subset_card.mp (show M≤W.card by omega)
  let Y := W \ X
  have f : M≤Y.card := by unfold Y;rw [card_sdiff_of_subset h];omega
  let U := (univ : Finset (Arm n))
  let g := fun j x => (val P i j x).toNat
  obtain ⟨X0,H,Y0,T,l,r,G⟩ := ForestQuietMany.many U X Y g
  obtain ⟨B,d,A,c,q,o,J⟩ := ForestQuietMany.many U Y0 X0 g
  have D : Disjoint A B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (T (d b))).2 (H (c a))
  have sub : A∪B⊆W := union_subset (c.trans (H.trans h)) (d.trans (T.trans sdiff_subset))
  have low {v : ℕ} (u : M≤2^U.card*(2^U.card*v)) : 2^m≤v := by
    rw [←mul_assoc,←pow_add] at u
    have a : U.card+U.card=4*(n+1) := by simp [U,Arm,IslandPortRatioRelay.Col];ring
    rw [a] at u
    unfold M at u
    rw [pow_add,mul_comm] at u
    exact Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos _)
  have A0 := low (e.symm.le.trans (l.trans (Nat.mul_le_mul_left _ o)))
  have B0 := low (f.trans (r.trans (Nat.mul_le_mul_left _ q)))
  refine ⟨A,B,D,A0,B0,fun x X => t x (sub X),?_⟩
  intro j
  constructor
  · intro x X y Y
    have Z := b j x (sub X) y (sub Y)
    rw [mul_sub,mul_sub,sub_sub_sub_comm,identity,identity,neg_sub_neg,abs_sub_comm] at Z
    exact Z
  have non (x) : 0≤val P i j x :=
    mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ (positive P i j).ne')
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le A0)
  obtain ⟨y,Y⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le B0)
  have side (u) (a : u∈A) (v) (b : v∈B) := G j (mem_univ _) u (c a) v (d b) x (c X) y (d Y)
  have back (u) (a : u∈A) (v) (b : v∈B) := J j (mem_univ _) v b u a y Y x X
  rcases lt_trichotomy (g j x) (g j y) with e|e|e
  · left;intro u h v t
    have := (side u h v t).mpr e
    unfold g at this;have := non u;have := non v;omega
  · right;right;intro u h v t
    have := side u h v t;have := back u h v t
    unfold g at *;have := non u;have := non v;omega
  right;left;intro u h v t
  have := (back u h v t).mpr e
  unfold g at this;have := non u;have := non v;omega
#print axioms exactMod
#print axioms grid
end
end IslandPortRatioQuietControlGrid
