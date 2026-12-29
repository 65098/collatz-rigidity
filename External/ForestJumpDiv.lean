import GuardLinkJumpGrid
namespace ForestJumpDiv

private theorem cop : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩

private theorem splitDiv {p q : ℤ} {A B C D R : ℕ} {x y : ℤ}
    (hp : p ≠ 0) (k : IsCoprime p q) (r : 0<R) (s : (R:ℤ) ∣ x) (t : (R:ℤ) ∣ y)
    (e : q^A*p^B*y=q^C*p^D*x) : (R:ℤ)*p^(B-D) ∣ x := by
  obtain ⟨u,rfl⟩ := s
  obtain ⟨v,rfl⟩ := t
  have hr : (R:ℤ) ≠ 0 := by positivity
  apply (mul_dvd_mul_iff_left hr).mpr
  by_cases h : D≤B
  · apply (k.pow (n := C)).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero D hp)).mp
    rw [←pow_add,Nat.add_sub_of_le h]
    refine ⟨q^A*v,?_⟩
    apply mul_left_cancel₀ hr
    linear_combination -e
  · rw [Nat.sub_eq_zero_of_le (by omega : B≤D),pow_zero];exact one_dvd _

theorem two {A B C D R : ℕ} {x y : ℤ} (r : 0<R) (s : (R:ℤ) ∣ x) (t : (R:ℤ) ∣ y)
    (e : (3:ℤ)^A*2^B*y=3^C*2^D*x) : (R:ℤ)*2^(B-D) ∣ x :=
  splitDiv (by decide) cop r s t e

theorem three {A B C D R : ℕ} {x y : ℤ} (r : 0<R) (s : (R:ℤ) ∣ x) (t : (R:ℤ) ∣ y)
    (e : (3:ℤ)^A*2^B*y=3^C*2^D*x) : (R:ℤ)*3^(A-C) ∣ x := by
  rw [mul_comm ((3:ℤ)^A) _,mul_comm ((3:ℤ)^C) _] at e
  exact splitDiv (by decide) cop.symm r s t e

theorem combine {R b c : ℕ} {x : ℤ} (r : 0<R) (p : (R:ℤ)*2^b ∣ x)
    (q : (R:ℤ)*3^c ∣ x) : (R:ℤ)*2^b*3^c ∣ x := by
  obtain ⟨u,rfl⟩ := dvd_trans (dvd_mul_right _ _) p
  have hr : (R:ℤ) ≠ 0 := by positivity
  rw [mul_assoc]
  exact (mul_dvd_mul_iff_left hr).mpr (cop.pow.mul_dvd
    ((mul_dvd_mul_iff_left hr).mp p) ((mul_dvd_mul_iff_left hr).mp q))

open Lean in
run_cmd do
  for (n, dep) in #[(`ForestJumpDiv.two,``splitDiv),
      (`ForestJumpDiv.three,``splitDiv),(`ForestJumpDiv.combine,`IsCoprime.mul_dvd)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJumpDiv
