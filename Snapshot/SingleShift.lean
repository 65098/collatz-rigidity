import Std
namespace SingleShift

theorem powerTwo (k : Nat) : 2^k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem exactThree (h t : Nat) (ht : t % 3 ≠ 0) :
    3^h ∣ 3^h*t ∧ ¬(3^(h+1) ∣ 3^h*t) := by
  refine ⟨⟨t,rfl⟩,?_⟩
  rintro ⟨r,hr⟩
  rw [Nat.pow_succ,Nat.mul_assoc] at hr
  have hp : 0 < 3^h := Nat.pow_pos (by decide)
  have e := Nat.eq_of_mul_eq_mul_left hp hr
  omega

theorem bothGaps (k d h : Nat) (hd : d < 2^k) (ha : (d+2^k)%3=0) :
    ¬(3^(h+1) ∣ 3^h*d) ∧ ¬(3^(h+1) ∣ 3^h*(2^k-d)) := by
  have hn := powerTwo k
  exact ⟨(exactThree h d (by omega)).2,
         (exactThree h (2^k-d) (by omega)).2⟩

-- Each cell stores the integer N*count-rowCount*colCount and a selection bit.
abbrev Cell := Int × Bool
def total : List Cell → Int
  | [] => 0
  | (v,_)::s => v + total s
def partialSum : List Cell → Int
  | [] => 0
  | (v,b)::s => (if b then v else 0) + partialSum s
def mass : List Cell → Int
  | [] => 0
  | (v,_)::s => (if 0 ≤ v then v else -v) + mass s

theorem signed (s : List Cell) :
    -(mass s) ≤ 2*partialSum s - total s ∧
    2*partialSum s - total s ≤ mass s := by
  induction s with
  | nil => decide
  | cons z s ih =>
    rcases z with ⟨v,b⟩
    cases b <;> simp only [mass,partialSum,total] <;>
      split <;> simp_all <;> omega

theorem anyEvent (s : List Cell) (h : total s = 0) :
    -(mass s) ≤ 2*partialSum s ∧ 2*partialSum s ≤ mass s := by
  have g := signed s
  omega

#print axioms bothGaps
#print axioms anyEvent
end SingleShift
