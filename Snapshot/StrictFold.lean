import FoldShell
namespace StrictFold
open CrossScale HeightGain FoldShell OddCharge
def size : Nat → Nat
  | 0 => 113
  | k+1 => 64 * size k + 49

theorem power (j H : Nat) (p : 2^j ≤ H) : Safe H (2^j) := by
  induction j with
  | zero =>
    refine ⟨0,rfl,?_⟩
    intro i hi
    rw [show i=0 by omega]
    exact p
  | succ j ih =>
    rw [Nat.pow_succ] at *
    apply back _ _ p
    rw [show T (2^j*2)=2^j by unfold T;split <;> omega]
    exact ih (by omega)

theorem grow (k : Nat) : 113+k ≤ size k ∧ 72*size k+56=2^(13+6*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [size,show 13+6*(k+1)=13+6*k+6 by omega,Nat.pow_add,← ih.2]
    omega

theorem yes (k : Nat) : anchor (size k) 6=1 := by
  have h := grow k
  generalize size k = m at *
  have q := power (13+6*k) (288*m) (by omega)
  rw [← h.2] at q
  have a : Safe (288*m) (12*(8*m+6)+2) := by
    apply back _ _ (by omega)
    rw [show T (12*(8*m+6)+2)=48*m+37 by unfold T; split <;> omega]
    apply back _ _ (by omega)
    rw [show T (48*m+37)=72*m+56 by unfold T; split <;> omega]
    exact q
  have b := ((ExitSieve.fork (8*m+6) (288*m) (by omega)).1).mpr ⟨by omega,a⟩
  simp [anchor,b]

theorem strict (k : Nat) :
    sum live (96*size k) (96*size k) + 48*size k <
    sum (miss (288*size k)) (144*size k) (144*size k) := by
  have h := grow k
  have q := yes k
  have g : ∀ n, 6<n → 1 ≤ bill (anchor (size k)) n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro p
      rw [bill]
      by_cases e : n=6
      · subst n;omega
      have := ih (by omega)
      omega
  have := g (size k) (by omega)
  have := permanent (size k)
  omega
#print axioms strict
end StrictFold
