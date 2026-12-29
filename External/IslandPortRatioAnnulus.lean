-- Lean 4.30.0-rc2. The forbidden height band is observable from the two pivot values.
import IslandPortRatioBlind
namespace IslandPortRatioAnnulus
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioHalve
open GuardDualTable GuardLinkFan GuardLinkSuffix StripTriStamp ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Port n} {x y K h : ℕ}
theorem reverse (a : 2^128≤n) (p : Valid P x) (q : Valid Q y) (L : Link P Q K) :
    (2:ℤ)^height n*|dx P x-dx Q y|≤8*(2:ℤ)^K*(|dz P x L.j L.b-dz Q y L.k L.c|+2) := by
  have c := compare p q L
  have r := (scale a p L).1
  have v : 0<(mult P L.j L.b:ℤ) := by unfold mult;split <;> positivity
  have w : 0<(den P L.j L.b:ℤ) := by unfold den;split <;> positivity
  let t := dz P x L.j L.b-dz Q y L.k L.c
  have s : (mult P L.j L.b:ℤ)*|dx P x-dx Q y| ≤ (den P L.j L.b:ℤ)*(|t|+2) := by
    rw [← abs_of_pos v,← abs_mul,abs_le]
    change |_- _ * t|≤_ at c
    rw [abs_le] at c
    constructor <;> linarith only [c,mul_le_mul_of_nonneg_left (le_abs_self t) w.le,
      mul_le_mul_of_nonneg_left (neg_le_abs t) w.le]
  apply le_of_mul_le_mul_left _ v
  change _ ≤ _*(8*2^K*(|t|+2))
  linarith only [mul_le_mul_of_nonneg_left s (show (0:ℤ)≤2^height n by positivity),
    mul_le_mul_of_nonneg_right r (show (0:ℤ)≤|t|+2 by positivity)]

theorem far (a : 2^128≤n) (p : Valid P x) (q : Valid Q y) (L : Link P Q h)
    (b : ¬Equal L x y) :
    (2:ℤ)^h*((radix n:ℤ)-2)≤(2:ℤ)^height n*|dx P x-dx Q y| := by
  let t := dz P x L.j L.b-dz Q y L.k L.c
  have c := dvd_sub (residue p L.j L.b) (residue q L.k L.c)
  have e : (radix n:ℤ)∣|t| := by
    rcases le_total 0 t with j|j
    · rw [abs_of_nonneg j];exact c
    rw [abs_of_nonpos j,dvd_neg];exact c
  have g := Int.le_of_dvd (abs_pos.mpr (show t≠0 from sub_ne_zero.mpr b)) e
  have w : 0<(den P L.j L.b:ℤ) := by unfold den;split <;> positivity
  have v : 0<(mult P L.j L.b:ℤ) := by unfold mult;split <;> positivity
  have d : (den P L.j L.b:ℤ)*((radix n:ℤ)-2)≤(mult P L.j L.b:ℤ)*|dx P x-dx Q y| := by
    have m := compare p q L
    change |_- _ * t|≤_ at m
    rw [abs_le] at m
    have s := mul_le_mul_of_nonneg_left g w.le
    rcases le_total 0 t with j|j
    · rw [abs_of_nonneg j] at s
      linarith only [m,s,mul_le_mul_of_nonneg_left (le_abs_self (dx P x-dx Q y)) v.le]
    rw [abs_of_nonpos j] at s
    linarith only [m,s,mul_le_mul_of_nonneg_left (neg_le_abs (dx P x-dx Q y)) v.le]
  apply le_of_mul_le_mul_left _ w
  linarith only [mul_le_mul_of_nonneg_right (scale a p L).2 (abs_nonneg (dx P x-dx Q y)),
    mul_le_mul_of_nonneg_left d (show (0:ℤ)≤2^h by positivity)]

variable {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
theorem either (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z w Q) (p : x∈P.S) (q : y∈Q.S)
    (e : low P x=low Q y) (l : F.h k≤h) (M : Link P Q h) :
    |(v:ℤ)-w|≤16*(2:ℤ)^(h-F.h k)+2 ∨
      (2:ℤ)^(h-F.h k)*((radix n:ℤ)-2)≤8*(|(v:ℤ)-w|+2) := by
  have A : Valid P x := ⟨g.1.1.1.1,g.2.1,p⟩
  have B : Valid Q y := ⟨f.1.1.1.1,f.2.1,q⟩
  have d : |dz P x P.c true-dz Q y Q.c true|=|(v:ℤ)-w| := by
    change |((low P x:ℤ)-(P.D P.i).v P.c)-((low Q y:ℤ)-(Q.D Q.i).v Q.c)|=_
    rw [g.2.2.2.2.1,f.2.2.2.2.1,←e,show ((low P x:ℤ)-v)-(low P x-w)=-(v-w:ℤ) by ring,abs_neg]
  by_cases t : Equal M x y
  · left;rw [←d];exact jump a A B (bottom g f) (tighten a A B M t)
  right
  have m := (far a A B M t).trans (reverse a A B (bottom g f))
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^F.h k by positivity)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l,←d]
  exact m.trans (le_of_eq (by change 8*(2:ℤ)^F.h k*(|dz P x P.c true-dz Q y Q.c true|+2)=_;ring))
#print axioms either
end
end IslandPortRatioAnnulus
