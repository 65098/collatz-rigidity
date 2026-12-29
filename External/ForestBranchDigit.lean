import ForestRectResult

namespace ForestBranchDigit
open Clock24 CrossScale ForestRectSpectrum ForestDeltaError Finset

def cost (p : ℕ) (w : ℤ) : ℤ := if w%2=0 then 0 else 3^(p-1)
def left (t p : ℕ) (w : ℤ) : ℕ := if w%2=0 then p else if p=0 then t+1 else p-1

theorem step (x t : ℕ) :
    odds x (t+1)=x%2+odds (T x) t ∧
    err x (t+1) (x%2+odds (T x) t)=2*err (T x) t (odds (T x) t)+3^odds (T x) t*(x%2:ℕ) := by
  constructor
  · rw [add_comm,ChargeLanding.splitOdds];simp [odds,run]
  have v : (2:ℤ)*↑(T x)=3^(x%2)*(x:ℤ)+↑(x%2) := by
    exact_mod_cast (show 2*T x=3^(x%2)*x+x%2 by
      unfold T
      rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> simp <;> omega)
  unfold err
  rw [add_comm t 1,shifted,show run x 1=T x by rfl,pow_add,pow_add]
  linear_combination 3^odds (T x) t * v

theorem pre (x t p : ℕ) (h : odds x t=p) (b : ℕ) (l : b<2) :
    2*err x t p+3^p*(b:ℤ)∈spec (t+1) (b+p) := by
  have ex : ∃ y, y%2=b ∧ odds (T y) t=p ∧ err (T y) t p=err x t p := by
    rcases show b=0 ∨ b=1 by omega with rfl|rfl
    · refine ⟨2*x,by omega,?_⟩
      rw [show T (2*x)=x by unfold T;split <;> omega]
      exact ⟨h,rfl⟩
    have inv : Nat.ModEq 3 (2^t*2^t) 1 := by
      rw [←mul_pow]
      simpa only [one_pow] using (show Nat.ModEq 3 (2*2) 1 by decide).pow t
    let d := 2^t*(2-x%3)
    let z := x+2^t*d
    have Z : z%3=2 := by
      have a := (inv.mul_right (2-x%3)).add_left x
      rw [one_mul,mul_assoc] at a
      exact a.trans (show Nat.ModEq 3 (x+(2-x%3)) 2 by unfold Nat.ModEq;omega)
    have s := DeepFork.shadow x d t
    rw [h] at s
    refine ⟨2*(z/3)+1,by omega,?_⟩
    rw [show T (2*(z/3)+1)=z by unfold T;split <;> omega]
    refine ⟨s.1,?_⟩
    unfold err z
    rw [s.2]
    push_cast
    ring
  obtain ⟨y,a,o,e⟩ := ex
  have v := step y t
  rw [a,o,e] at v
  rw [←v.2]
  exact hit v.1

theorem digit (t p : ℕ) (u w : ℤ) :
    2*u+w∈spec (t+1) p ↔ u+(w-cost p w)/2∈spec t (left t p w) := by
  have odd (m : ℕ) : (3:ℤ)^m%2=1 := by
    obtain ⟨j,h⟩ := (show Odd (3:ℤ) from ⟨1,rfl⟩).pow (n:=m)
    omega
  constructor
  · intro H
    obtain ⟨x,X,e⟩ := mem_image.mp H
    have O := (mem_filter.mp X).2
    obtain ⟨a,b⟩ := step x t
    rw [←a,O,e] at b
    rw [O] at a
    rcases show x%2=0 ∨ x%2=1 by omega with r|r
    · rw [r,Nat.cast_zero,mul_zero] at b
      rw [r,zero_add] at a
      have W : w%2=0 := by omega
      rw [cost,left,if_pos W,if_pos W,a,show u+(w-0)/2=err (T x) t (odds (T x) t) by omega]
      exact hit rfl
    rw [r,Nat.cast_one,mul_one] at b
    rw [r] at a
    have := odd (odds (T x) t)
    have W : w%2≠0 := by omega
    rw [cost,left,if_neg W,if_neg W,if_neg (by omega : p≠0),
        show p-1=odds (T x) t by omega,
        show u+(w-3^odds (T x) t)/2=err (T x) t (odds (T x) t) by omega]
    exact hit rfl
  intro H
  obtain ⟨x,X,e⟩ := mem_image.mp H
  have O := (mem_filter.mp X).2
  unfold cost left at *
  by_cases W : w%2=0
  · simp only [if_pos W] at O e
    have a := pre x t p O 0 (by decide)
    rw [zero_add,e,Nat.cast_zero,mul_zero,show 2*(u+(w-0)/2)+0=2*u+w by omega] at a
    exact a
  simp only [if_neg W] at O e
  have b := ForestGateFiber.oddCount x t
  have P : p≠0 := by intro h;rw [if_pos h] at O;omega
  rw [if_neg P] at O e
  have a := pre x t (p-1) O 1 (by decide)
  have := odd (p-1)
  rw [e,Nat.cast_one,mul_one,show 1+(p-1)=p by omega,
      show 2*(u+(w-3^(p-1))/2)+3^(p-1)=2*u+w by omega] at a
  exact a

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchDigit.step, #[`ChargeLanding.splitOdds,``shifted]),
      (`ForestBranchDigit.pre, #[`ForestBranchDigit.step,`DeepFork.shadow,`ForestRectSpectrum.hit]),
      (`ForestBranchDigit.digit, #[`ForestBranchDigit.step,`ForestBranchDigit.pre,
        `ForestRectSpectrum.hit,`ForestGateFiber.oddCount])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchDigit
