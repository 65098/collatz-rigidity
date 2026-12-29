import Proofs.ResidualMass
import Proofs.Bridge

namespace CollatzResearch
open FoldShell OddCharge CrossScale WordClasses
open Classical

theorem doubledLive (x : Nat) : live (2*x) = live x := by
  have e : run (2*x) 1=x := by simp [run,T]
  unfold live
  simp only [WordCover.reach (2*x) 1,e]

theorem doubleInterval (a l : Nat) :
    sum live a l ≤ sum live (2*a) (2*l) := by
  induction l with
  | zero => simp [sum,bill]
  | succ l ih =>
    unfold sum at *
    rw [Nat.mul_succ,bill,bill,bill,← Nat.mul_add,doubledLive]
    omega

theorem inside (a b c : Nat) (p : a≤b) (q : b≤c) :
    sum live b (c-b) ≤ sum live a (c-a) := by
  rw [show c-a=(b-a)+(c-b) by omega,join,show a+(b-a)=b by omega]
  exact Nat.le_add_left _ _

theorem shells (N m a : Nat) (h : N≤2^m*a) :
    sum live a (N-a) ≤ m*sum live N N := by
  induction m generalizing a with
  | zero => simp at h; simp [show N-a=0 by omega,sum,bill]
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    have s := ih (2*a) h
    rw [Nat.succ_mul]
    by_cases p : N≤a
    · simp [show N-a=0 by omega,sum,bill]
    have d := doubleInterval a (N-a)
    rw [show 2*(N-a)=2*N-2*a by omega] at d
    by_cases q : 2*a≤N
    · rw [show 2*N-2*a=(N-2*a)+N by omega,join,show 2*a+(N-2*a)=N by omega] at d
      omega
    · have r := inside N (2*a) (2*N) (by omega) (by omega)
      rw [show 2*N-N=N by omega] at r
      omega

/-- Positive starts strictly below N. No contribution from zero. -/
noncomputable def badPrefix (N : Nat) := sum live 1 (N-1)

theorem prefixShell (N m : Nat) (h : 0<N) :
    badPrefix N ≤ (N-1)/2^m + m*sum live N N := by
  let q := (N-1)/2^m
  have t : 0<2^m := Nat.pow_pos (by decide)
  have l : q≤N-1 := Nat.div_le_self _ _
  have e : N≤2^m*(1+q) := by
    have r := Nat.mod_lt (N-1) t
    have s := Nat.mod_add_div (N-1) (2^m)
    rw [Nat.mul_add,Nat.mul_one]
    unfold q
    omega
  have u (j : Nat) : sum live 1 j ≤ j := by
    unfold sum
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      have r : live (1+j) ≤ 1 := by unfold live;split <;> omega
      rw [bill];omega
  change sum live 1 (N-1) ≤ q + _
  rw [show N-1=q+(N-(1+q)) by omega,join]
  exact Nat.add_le_add (u q) (shells N m _ e)

theorem shellLower (N m c : Nat) (h : 0<N) (p : N≤c*badPrefix N)
    (q : 2*c≤2^m) : N ≤ 2*c*m*sum live N N := by
  have s := Nat.mul_le_mul_left c (prefixShell N m h)
  rw [Nat.mul_add] at s
  have r := Nat.mul_le_mul_right ((N-1)/2^m) q
  have u := Nat.mod_add_div (N-1) (2^m)
  rw [Nat.mul_assoc] at r
  rw [Nat.mul_assoc (2*c),Nat.mul_assoc]
  omega

/-- Both analytic inputs remain explicit. Depth may depend arbitrarily on N. -/
theorem convergenceFromShells
    (density : (∃ x, 0<x ∧ ¬GateTest.Converges x) →
      ∃ c N₀ : Nat, ∀ N≥N₀, N≤c*badPrefix N)
    (sparse : ∀ A L : Nat, ∃ N d, L<N ∧ A*MultiCover.tail N d N N < N) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨c,L,g⟩ := density ⟨x,p,h⟩
  obtain ⟨N,d,l,r⟩ := sparse (2*c*(2*c)) L
  have a := shellLower N (2*c) c (by omega) (g N (by omega))
    (Nat.le_of_lt (Nat.lt_two_pow_self))
  rw [residualSplit N d (by omega),Nat.mul_add] at r
  omega

/-- Unrestricted depth does not weaken the required permanent-omission estimate. -/
theorem sparseIff :
    (∀ A L : Nat, ∃ N d, L<N ∧ A*MultiCover.tail N d N N < N) ↔
    (∀ A L : Nat, ∃ N, L<N ∧ A*sum live N N < N) := by
  constructor
  · intro s A L
    obtain ⟨N,d,p,h⟩ := s A L
    rw [residualSplit N d (by omega),Nat.mul_add] at h
    exact ⟨N,p,by omega⟩
  · intro s A L
    obtain ⟨N,p,h⟩ := s A L
    obtain ⟨D,r⟩ := stabilizes N (by omega)
    exact ⟨N,D,p,by rw [r D (Nat.le_refl _)];exact h⟩

end CollatzResearch
