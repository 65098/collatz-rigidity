import ShellFloor

/-! An integer-clock record for a trajectory whose remaining minimum
lies strictly above two thirds of its initial height. -/
namespace FloorSlowRecord
open Finset

theorem tilt : (3:ℕ)^100 < 2^159 := by decide +kernel

theorem record (f : ℕ → ℕ) {J b : ℕ} (l : 59≤J) (p : 0<b) (e : f J=b)
    (m : ∀ i≤J, b≤f i) (a : 2*f 0<3*b) :
    ∃ r<59, r≤J ∧ 2*f r<3*b ∧
      ∀ i≤J-r, (f r)^100 ≤ 2^i*(f (r+i))^100 := by
  let g := fun j : ℕ => 2^j*(f j)^100
  obtain ⟨r,u,v⟩ := exists_min_image (range (J+1)) g (by simp)
  have h := Nat.le_of_lt_succ (mem_range.mp u)
  have t : 2^r*(f r)^100 ≤ (f 0)^100 := by
    simpa [g] using v 0 (mem_range.mpr (Nat.succ_pos J))
  have d : f r ≤ f 0 := by
    apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ)≠0) (Nat.zero_le _)
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)).trans t
  have s : r<59 := by
    by_contra! q
    have z : 2^59*(f J)^100 ≤ (f 0)^100 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
        (Nat.pow_le_pow_left (e.le.trans (m r h)) 100)).trans t
    have y := Nat.mul_le_mul_left (2^100) z
    rw [e,←mul_assoc,←pow_add,←mul_pow] at y
    have w := Nat.pow_lt_pow_left a (by decide : (100:ℕ)≠0)
    rw [mul_pow 3] at w
    exact (y.trans_lt w).not_ge (Nat.mul_lt_mul_of_pos_right tilt (by positivity : 0<b^100)).le
  refine ⟨r,s,s.le.trans l,by omega,?_⟩
  intro i hi
  have t := v (r+i) (mem_range.mpr (by omega))
  unfold g at t
  rw [pow_add,mul_assoc] at t
  exact le_of_mul_le_mul_left t (Nat.two_pow_pos r)

#print axioms tilt
#print axioms record
end FloorSlowRecord
