import GuardLinkOrbitRows
namespace ForestTernaryCut
open ForestGateFamily StripPreSpan

def bits (n : ℕ) := height n-g n+6

theorem cut {n : ℕ} (a : 2^128≤n) :
    ∃ k : ℕ,k≤height n ∧ 2^height n<3^k ∧ 3^k≤3*2^height n ∧
      3^k+2^bits n*k≤2^bits n*(tol n-1) := by
  have h := (StripPoolRates.room a).1
  have p : (2:ℕ)^height n<3^height n := Nat.pow_lt_pow_left (by decide) (by omega)
  have ex : ∃ k : ℕ, (2:ℕ)^height n<3^k := ⟨_,p⟩
  let k := Nat.find ex
  have l : k ≤ height n := Nat.find_min' ex p
  have w : 2^height n<3^k := Nat.find_spec ex
  have j : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at w
    exact w.not_ge (Nat.two_pow_pos _)
  have u : 3^k≤3*2^height n := by
    have r : ¬2^height n<3^(k-1) := Nat.find_min ex (show k-1<k by omega)
    rw [←Nat.sub_add_cancel j,pow_succ']
    exact Nat.mul_le_mul_left _ (le_of_not_gt r)
  refine ⟨k,l,w,u,?_⟩
  have aux (t : ℕ) (b : 16≤t) : 800*(t+4)≤2^t := by
    induction t,b using Nat.le_induction with
    | base => decide
    | succ t b ih => rw [pow_succ];omega
  have v : 2*(k+1)≤tol n := by
    unfold tol g
    have := aux (height n/200-3) (by omega)
    omega
  have eq : 2^bits n*tol n=2^height n*8 := by
    unfold tol
    rw [←pow_add,show bits n+(g n-3)=height n+3 by unfold bits g;omega,pow_add,show (2:ℕ)^3=8 by decide]
  have r := Nat.mul_le_mul_left (2^bits n) v
  rw [eq,mul_left_comm,Nat.mul_add,mul_one] at r
  rw [Nat.mul_sub,eq,mul_one]
  omega

open Lean in
run_cmd do
  let n := `ForestTernaryCut.cut
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolRates.room,`Nat.find_min,`Nat.find_spec] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTernaryCut
