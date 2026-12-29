-- Lean 4.30.0-rc2. Exponential relative saving, but the absolute bound exceeds the entire fan.
import GuardLinkVector
namespace GuardLinkVectorScale
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkCollapse GuardLinkVector
open GuardLinkSharpBand GuardLinkJointCount ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
def factor (n : ℕ) := 3*(n+2)^6
theorem ratio (n k : ℕ) : A n k=factor n*rad n k := by
  unfold A factor cap depth rad
  rw [pow_succ 2 (k-height n)]
  ring
theorem gain (n k : ℕ) : (2*(n+2)^6)*(rad n k+1)≤A n k+1 := by
  rw [ratio]
  have b : 2≤rad n k := by unfold rad;have := Nat.two_pow_pos (k-height n);omega
  unfold factor
  linarith only [Nat.mul_le_mul_left ((n+2)^6) b]
theorem accumulated (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    (p : E.Nonempty) :
    (V.image (vec E D i)).card*(2*(n+2)^6)^(E.card-1) ≤ (A n (F.h k)+1)^E.card := by
  apply le_trans (Nat.mul_le_mul_right _ (GuardLinkVector.count a l d h s p))
  rw [mul_assoc, mul_comm ((rad n (F.h k)+1)^_),←mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (gain n (F.h k)) (E.card-1)))
  rw [←pow_succ', Nat.sub_add_cancel (card_pos.mpr p)]
theorem choices (a : 5000≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v)) :
    V.card≤2^(F.h r-F.h k) := by
  rw [←card_range (2^_)]
  apply card_le_card_of_injOn (fun v => tail (F.h r-F.h k) (D v) (D v).i)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro v p w b e
  exact (pivot a l (h v p) (h w b)).mpr e
theorem sizeGap (a : 5000≤n) (d : Ok F) :
    2^(F.h r-F.h k)<rad n (F.h k) := by
  have t := Nat.pow_le_pow_left (show 1000*(n+2)≤1001*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at t
  have := (d.2 r).1.2
  have := (d.2 k).1.1
  have q : F.h r-F.h k≤F.h k-height n := by unfold height;omega
  unfold rad
  have := Nat.pow_le_pow_right (by decide : 0<2) q
  have := Nat.two_pow_pos (F.h k-height n)
  omega
theorem obstruction (a : 5000≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v)) (m : ℕ) :
    V.card < (A n (F.h k)+1)*(rad n (F.h k)+1)^(m-1) := by
  have g := (choices a l h).trans_lt (sizeGap a d)
  rw [ratio]
  apply g.trans_le
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  exact le_trans (Nat.le_mul_of_pos_left _ (show 0<factor n by unfold factor;positivity))
    (Nat.le_succ _)
#print axioms accumulated
#print axioms obstruction
end
end GuardLinkVectorScale
