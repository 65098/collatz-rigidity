-- Lean 4.30.0-rc2. Only relative time and one bit are needed.
import IslandPortJoint
namespace IslandPortPhase
open IslandPortCharge IslandRestart IslandLadder OddCharge Clock24 CrossScale
open PrimitiveRoots Classical
noncomputable section
def scale (D x i : ℕ) : ℝ := 3^odds x i*2^D/2^i
theorem size {D x i : ℕ} (p : First D x i) :
    1/2≤scale D x i ∧ scale D x i≤1 := by
  unfold scale
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ 2]
    exact_mod_cast before p
  rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast p.1

theorem line {x h k d i : ℕ} (a : d+7*k≤h) (p : 0<k) (g : ¬Fail k h x)
    (b : 6*h≤2^k) (w : First (d+k) x i) :
    scale (d+k) x i*x≤(2:ℝ)^(d+k)*run x i ∧
    (2:ℝ)^(d+k)*run x i≤scale (d+k) x i*(x+(6*k+1:ℝ)*2^(d+k)) := by
  have l := ordered x i
  have u := IslandPortWidth.box a p g b w
  unfold base top at *
  unfold scale
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor
  · rw [mul_right_comm, mul_comm _ ((2:ℝ)^i),mul_left_comm,← mul_assoc,mul_assoc ((2:ℝ)^(d+k)),mul_comm ((2:ℝ)^(d+k))]
    exact_mod_cast Nat.mul_le_mul_right (2^(d+k)) l
  · rw [mul_right_comm (3^_),mul_comm _ ((2:ℝ)^i),mul_left_comm,← mul_assoc,mul_assoc ((2:ℝ)^(d+k)),mul_comm ((2:ℝ)^(d+k))]
    exact_mod_cast Nat.mul_le_mul_right (2^(d+k)) u

def factor (D x i j : ℕ) := scale D (x+1) j / scale D x i

theorem fit {x h k d i j r y z : ℕ} (a : d+7*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (l : Cell h k d r 0 y i x) (u : Cell h k d r 1 z j x) :
    |(z:ℝ)-factor (d+k) x i j*y|≤6*k+2 := by
  obtain ⟨_,g,w,rfl⟩ := l
  obtain ⟨_,f,v,rfl⟩ := u
  simp only [Nat.add_zero] at *
  have L := line a p g b w
  have U := line a p f b v
  push_cast at U
  have s := size w
  have t := size v
  let A := scale (d+k) x i
  let B := scale (d+k) (x+1) j
  have m : 0<A := by unfold A;linarith
  have n : 0<B := by unfold B;linarith
  have z : (1:ℝ)≤2^(d+k) := one_le_pow₀ (by norm_num)
  have o := mul_le_mul_of_nonneg_left L.1 n.le
  have q := mul_le_mul_of_nonneg_left L.2 n.le
  have c := mul_le_mul_of_nonneg_left U.1 m.le
  have e := mul_le_mul_of_nonneg_left U.2 m.le
  have h1 := mul_le_mul_of_nonneg_left t.2 (show 0≤A*(1+(6*k+1:ℝ)*2^(d+k)) by positivity)
  have h2 := mul_le_mul_of_nonneg_left z m.le
  unfold factor
  rw [div_mul_eq_mul_div]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ m]
    apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^(d+k) by positivity)
    have mn := mul_pos m n
    unfold A B at *
    linarith only [q,c,h1,h2,mn]
  · rw [sub_le_comm,le_div_iff₀ m]
    apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)^(d+k) by positivity)
    have mn := mul_pos m n
    unfold A B at *
    linarith only [o,e,h1,h2]

theorem rigid {D x y i j m n : ℕ}
    (a : First D x i) (b : First D (x+1) j)
    (c : First D y m) (d : First D (y+1) n)
    (e : i+n=m+j)
    (f : scale D x i≤scale D (x+1) j ↔ scale D y m≤scale D (y+1) n) :
    factor D x i j=factor D y m n := by
  have w (u v r s : ℕ) :
      scale D u r*scale D v s =
      3^(odds u r+odds v s)*((2:ℝ)^D*2^D)/2^(r+s) := by
    unfold scale;rw [div_mul_div_comm,pow_add,pow_add];ring
  have h (u v r s : ℝ) (l : 1/2≤u ∧ u≤1) (p : 1/2≤v ∧ v≤1)
      (q : 1/2≤r ∧ r≤1) (t : 1/2≤s ∧ s≤1) (g : u≤v ↔ r≤s) :
      u*s < 3*(r*v) := by
    by_cases o : u≤v
    · nlinarith [mul_le_mul_of_nonneg_left o (by linarith : 0≤s),
        mul_le_mul_of_nonneg_right (by linarith : s<3*r).le (by linarith : 0≤v),
        mul_pos (by linarith : 0<3*r-s) (by linarith : 0<v)]
    have z := mt g.mpr o
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge z) (by linarith : 0≤u),
      mul_pos (by linarith : 0<3*v-u) (by linarith : 0<r)]
  have l := h _ _ _ _ (size a) (size b) (size c) (size d) f
  have p := h _ _ _ _ (size c) (size d) (size a) (size b) f.symm
  unfold factor
  rw [div_eq_div_iff (by have := size a;linarith) (by have := size c;linarith),
    mul_comm,mul_comm (scale D (y+1) n)]
  rw [w,w,e] at l p ⊢
  let C := ((2:ℝ)^D*2^D)
  have J (u v : ℕ) (t : 3^u*C/2^(m+j)<3*(3^v*C/2^(m+j))) : u≤v := by
    by_contra! o
    rw [← mul_div_assoc,← mul_assoc (3:ℝ) (3^v),← pow_succ'] at t
    exact t.not_ge (by unfold C;gcongr <;> norm_num <;> omega)
  have z := Nat.le_antisymm (J _ _ l) (J _ _ p)
  rw [z]
#print axioms fit
#print axioms rigid
end
end IslandPortPhase
