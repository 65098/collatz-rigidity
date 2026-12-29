import ShellHarmonicLow
import Q1RepeatGate
import Q3ShellOdd

/-! A high odd path whose terminal point has been seen before
remains high for the entire future, including the intermediate even steps. -/
namespace ShellTargetRepeat
open Finset FloorAll Q1Retention CrossScale
variable {b n L : ℕ} {B : Finset ℕ}

theorem high (p : ∀ i ≤ n, 2^L ≤ S^[i] b)
    (e : ∃ j < n, S^[n] b = S^[j] b) (t : ℕ) : 2^L ≤ S^[t] b := by
  obtain ⟨j,l,e⟩ := e
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases a : t ≤ n
    · exact p t a
    have r := ih (t-n+j) (by omega)
    rw [Function.iterate_add_apply,←e,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at r
    exact r

theorem all (o : b%2=1) (p : ∀ i ≤ n, 2^L ≤ S^[i] b)
    (e : ∃ j < n, S^[n] b = S^[j] b) (t : ℕ) : 2^L ≤ run b t := by
  apply le_trans _ (Q1RepeatGate.strip _)
  rw [Q3ShellOdd.project,od _ o]
  exact high p e _

theorem bound (l : 3≤L)
    (p : ∀ b ∈ B, b%2=1 ∧ b < 2^n ∧ ∀ i ≤ n, 2^L ≤ S^[i] b)
    (e : ∀ b ∈ B, ∃ j < n, S^[n] b = S^[j] b) :
    (∑ b ∈ B, (1:ℝ)/b) ≤ (n:ℝ)*fee L := by
  apply ShellHarmonicLow.late_mass l (fun b h => ⟨(p b h).1,(p b h).2.1⟩)
  exact fun b h t _ => all (p b h).1 (p b h).2.2 (e b h) t

#print axioms high
#print axioms all
#print axioms bound
end ShellTargetRepeat
