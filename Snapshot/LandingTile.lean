import ChargeLanding

namespace LandingTile
open CrossScale Clock24 ChargeLanding OddCharge

-- z lies in the half-open octave [A / 2^n, 2A / 2^n).
def hit (A z n : Nat) := A ≤ 2^n*z ∧ 2^n*z < 2*A

instance (A z n : Nat) : Decidable (hit A z n) := by
  unfold hit
  infer_instance

-- Exact tiling behind the random final cut, including both endpoints.
theorem tile (A z n m : Nat) :
    bill (fun i => if hit A z (n+i) then 1 else 0) (m+1) =
      if A ≤ 2^(n+m)*z ∧ 2^n*z < 2*A then 1 else 0 := by
  induction m with
  | zero => simp [bill,hit]
  | succ m ih =>
    have le : 2^n*z ≤ 2^(n+m)*z :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [bill,ih,Nat.add_succ]
    simp only [hit,Nat.pow_succ,Nat.mul_right_comm (2^(n+m)) 2]
    split <;> split <;> split <;> omega

-- The two cuts may be at different heights, times and odd counts.
theorem splice (x y i j a b : Nat) :
    (run x (i+a)=run y (j+b) ∧ i+a=j+b ∧ odds x (i+a)=odds y (j+b)) ↔
    (run (run x i) a=run (run y j) b ∧ i+a=j+b ∧
     odds x i + odds (run x i) a=odds y j + odds (run y j) b) := by
  rw [shifted,shifted y,splitOdds,splitOdds y]

-- Clearing denominators in the comparison of the two corrections.
theorem ratio (x y i j a b : Nat)
    (e : run x (i+a)=run y (j+b)) (t : i+a=j+b)
    (k : odds x (i+a)=odds y (j+b)) :
    top x (i+a) * base y (j+b) * x = top y (j+b) * base x (i+a) * y := by
  have w : top x (i+a) = top y (j+b) := by unfold top;rw [e,t]
  unfold base
  rw [w,k]
  ac_rfl

end LandingTile
