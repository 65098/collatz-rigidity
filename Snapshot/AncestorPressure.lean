import ClockSection
import Proofs.DepthBarrier
namespace AncestorPressure
open CrossScale Clock24 ChargeLanding ClockSection

def FloorAt (v a : Nat) := ∀ y i, run y i = v → a ≤ y

theorem inverseBound (y i : Nat) : 3^odds y i * y ≤ 2^i * run y i := by
  induction i with
  | zero => simp [odds,run]
  | succ i ih =>
    have u (z : Nat) : 3^(z%2)*z ≤ 2*T z := by
      have h := Nat.mod_lt z (show 0<2 by decide)
      unfold T
      split
      · rename_i e; rw [e]; simp; omega
      · rw [show z%2=1 by omega]; simp; omega
    rw [odds,run,Nat.pow_add,Nat.pow_succ,Nat.mul_right_comm (3^odds y i)]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ih)
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (run y i)]
    exact Nat.mul_le_mul_left _ (u _)

theorem allWords {v a y i : Nat} (p : FloorAt v a) (e : run y i=v) :
    3^odds y i*a ≤ 2^i*v := by
  have h := inverseBound y i
  rw [e] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (p y i e)) h

theorem trailing {v a k m : Nat} (p : FloorAt v a) (h : v+1=3^k*m) :
    3^k*(a+1) ≤ 2^k*(v+1) := by
  have g : 0<m := by cases m with | zero => simp at h | succ => omega
  have q := Nat.mul_pos (show 0<2^k by exact Nat.pow_pos (by decide)) g
  let y := 2^k*m-1
  have r : y+1=2^k*m := by unfold y;omega
  have e := DepthBarrier.climb k y m r
  have b := p y k (by omega)
  rw [h,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sameAncestor {x v w y i j : Nat} (free : ∀ l n, run x l=run x n → l=n)
    (pv : Section x v) (pw : Section x w) (e : run y i=v) (g : run y j=w) : v=w := by
  rcases Nat.le_total i j with l|l
  · have h : run v (j-i)=w := by rw [← e,← shifted,Nat.add_sub_of_le l,g]
    have := antichain free pv pw h
    rw [this,run] at h
    exact h
  · have h : run w (i-j)=v := by rw [← g,← shifted,Nat.add_sub_of_le l,e]
    have := antichain free pw pv h
    rw [this,run] at h
    exact h.symm

#print axioms allWords
#print axioms trailing
#print axioms sameAncestor
end AncestorPressure
