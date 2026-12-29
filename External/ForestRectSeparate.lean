import ForestRectInj

namespace ForestRectSeparate

theorem separate {x y k t p e z : ℕ} (X:x<2*3^k) (Y:y<2*3^k) (N:x≠y)
    (E:2≤e) (B:3^k*(e+2)<2^t) :
    let h:ℤ:=3^p*((x:ℤ)-y)
    let c:ℤ:=(2:ℤ)^t*z-3^(p+k)*(e:ℤ)
    h≠0 ∧ c≠0 ∧ c≠h ∧ c≠ -h := by
  intro h c
  have v := Nat.mul_le_mul_left (3^k) E
  rw [mul_add,mul_comm (3^k) 2] at B
  rw [mul_comm (3^k) 2] at v
  have step (a b : ℕ) (A:a<2*3^k) (D:b<2*3^k) : c≠3^p*((a:ℤ)-b) := by
    intro eq
    have g : 0<3^k*e+a-b := by omega
    have l : 3^k*e+a-b<2^t := by omega
    have w : (2:ℤ)^t*z-3^(p+0)*((3^k*e+a-b:ℕ):ℤ)=0 := by
      rw [Int.natCast_sub (by omega : b≤3^k*e+a),add_zero]
      push_cast
      unfold c at eq
      rw [pow_add] at eq
      linarith only [eq]
    exact ForestDeltaError.nonzero g l w
  refine ⟨mul_ne_zero (by positivity) (sub_ne_zero.mpr (by omega)),?_,step x y X Y,?_⟩
  · simpa using step x x X X
  · simpa only [h,←mul_neg,neg_sub] using step y x Y X

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectSeparate.separate, #[`ForestDeltaError.nonzero])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectSeparate
