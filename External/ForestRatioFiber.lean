import ForestJumpFiber

namespace ForestRatioFiber
open Finset

theorem refineMod {u v X Y x y : ℤ} {R : ℕ} (c : IsCoprime u v)
    (a : (R:ℤ)∣X) (b : (R:ℤ)∣x) (p : (R:ℤ)∣Y) (q : (R:ℤ)∣y)
    (e : v*Y-u*X=v*y-u*x) : (R:ℤ)*v∣X-x := by
  obtain ⟨s,t,w⟩ := c
  obtain ⟨m,l⟩ := dvd_sub a b
  obtain ⟨n,h⟩ := dvd_sub p q
  refine ⟨s*n+t*m,?_⟩
  calc
    X-x = (s*u+t*v)*(X-x) := by rw [w,one_mul]
    _ = s*v*(Y-y)+t*v*(X-x) := by linear_combination -s*e
    _ = _ := by rw [l,h]; ring

theorem cover (S : Finset ℕ) (f : ℕ → ℤ) (K : ℕ)
    (p : ∀ z∈S.image f, (S.filter (fun i => f i=z)).card≤K) :
    S.card ≤ (S.image f).card*K := by
  rw [card_eq_sum_card_fiberwise (t:=S.image f) (f:=f) (fun _ h => mem_image_of_mem f h)]
  exact sum_le_card_nsmul _ _ _ p

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRatioFiber.refineMod, #[`IsCoprime,`dvd_sub]),
      (`ForestRatioFiber.cover, #[`Finset.card_eq_sum_card_fiberwise,`Finset.sum_le_card_nsmul])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRatioFiber
