import UnitTailGood
import RootGap
import Q1RepeatGate

/-! Prefix height and short forward extensions of a good inverse word. -/
namespace FloorGoodHeight
open UnitWord UnitTail Q1Retention CrossScale
variable {B i j k b y z : ℕ} {w : List ℕ}

theorem height (t : (b+4)*2^B < y) (p : w ∈ good B i) (a : legal y w) :
    3^(i/8)*b < endpoint y w := by
  obtain ⟨l,_,r⟩ := mem_good.mp p
  have d : slow B w := fun j h => (r j (h.trans l.le)).1
  have g := (gap a d).2
  have u := precision (final_slow d) (show 8*(i/8) ≤ w.length by rw [l];omega)
  have v : ((b:ℝ)+4)*2^B < y := by exact_mod_cast t
  have q : factor w.length w.sum * (3^(i/8)*(b:ℝ)) <
      factor w.length w.sum * endpoint y w := by
    rw [←mul_assoc]
    have h := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) b)
    have e : 0 ≤ (4:ℝ)*2^B*(6/7:ℝ)^w.length := by positivity
    linarith only [g,h,v,e]
  exact_mod_cast (lt_of_mul_lt_mul_left q (factor_pos _ _).le)

theorem take (t : (b+4)*2^B < y) (p : w ∈ good B i) (a : legal y w) (l : j ≤ i) :
    3^(j/8)*b < endpoint y (w.take j) :=
  height t (take_good p l) (RootGap.partialLegal a j)

theorem growth (z k : ℕ) : S^[k] z ≤ 2^k*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 2 ih)
    apply le_trans (Q1RepeatGate.strip _)
    unfold T
    split <;> omega

theorem source (t : (b+4)*2^B < y) (p : w ∈ good B i) (a : legal y w)
    (e : S^[k] z = endpoint y w) (l : 8*k ≤ i) : b < z := by
  by_contra! h
  apply (height t p a).not_ge
  rw [← e]
  apply (growth z k).trans
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 2≤3) k).trans
    (Nat.pow_le_pow_right (by decide) (by omega))) h

#print axioms take
#print axioms source
end FloorGoodHeight
