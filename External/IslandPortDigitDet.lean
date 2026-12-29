-- Lean 4.30.0-rc2. Two same-offset pairs, asynchronous clocks. High needed only on opposite corners.
import StripLowOdd
namespace IslandPortDigitDet
open StripLowOdd OddCharge CrossScale Clock24 Classical
theorem budget {R m y : ℕ} (p : high R m y) :
    (R-m)*top y m ≤ R*base y m := by
  have h := upper y m R (fun _ => 1) (by simpa [high] using p)
  have b (n) : bill (fun _ => 1) n=n := by induction n <;> simp_all only [bill]
  rw [b] at h
  have e : loss y m + base y m = top y m := Nat.sub_add_cancel (ordered _ _)
  rw [Nat.sub_mul,← e,mul_add R]
  rw [← e] at h
  omega

theorem det {R m t x z C : ℕ} (r : 0<R) (_l : x<z) (b : x≤C) (c : 0<C)
    (h : run (x+C) m=run x t) (g : run (z+C) m=run z t)
    (p : high R t x) (q : high R m (z+C))
    (a : odds (x+C) m=odds (z+C) m) (o : odds x t=odds z t) :
    R*(z-x) ≤ 2*(m+t)*z := by
  have u : (R-t)*(R-m)*((x+C)*z) ≤ R*R*(x*(z+C)) := by
    have v := Nat.mul_le_mul (budget p) (budget q)
    rw [mul_mul_mul_comm (R-t),mul_mul_mul_comm R] at v
    have e : top x t * top (z+C) m=top (x+C) m * top z t := by
      unfold top;rw [h,g];ring
    rw [e] at v
    have w := (Nat.mul_le_mul_left ((R-t)*(R-m)) (Nat.mul_le_mul
      (ordered (x+C) m) (ordered z t))).trans v
    unfold base at w
    rw [a,o,mul_mul_mul_comm (3^_) (x+C),mul_mul_mul_comm (3^_) x,
      mul_comm (3^odds z t) (3^odds (z+C) m),mul_left_comm ((R-t)*(R-m)),
      mul_left_comm (R*R)] at w
    exact Nat.le_of_mul_le_mul_left w (by positivity)
  have v : R*R ≤ (R-t)*(R-m)+R*(m+t) := by
    by_cases h : m≤R ∧ t≤R
    · have e : R-t+t=R := by omega
      have f : R-m+m=R := by omega
      nlinarith only [congrArg (fun i => i*(R-m+m)) e,congrArg (fun i => R*i) f,Nat.zero_le (t*m),congrArg (fun i => i*m) e,congrArg (fun i => t*i) f]
    exact (Nat.mul_le_mul_left R (by omega : R≤m+t)).trans (Nat.le_add_left ..)
  have d : R*R*((x+C)*z) ≤ R*R*(x*(z+C))+R*(m+t)*(2*C*z) := by
    apply (Nat.mul_le_mul_right _ v).trans
    rw [add_mul]
    exact Nat.add_le_add u (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (by omega)))
  apply Nat.le_of_mul_le_mul_left _ (show 0<R*C by positivity)
  rw [Nat.mul_sub,Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [d]
#print axioms det
end IslandPortDigitDet
