import TripleCover
namespace TriplePath
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
include even odd

theorem pair (k : Nat) (n : Nat) (eq : n = 2*k+1) :
    f (6*n+2) = f n ∧ f (12*n+1) = f (3*n) ∧
    f (12*n+2) = f (6*n+1) ∧ f (4*n+1) = f n ∧
    f (6*n+1) = f (9*(4*n+1)) := by
  have v := even (9*n+1)
  have a := even (3*n+1)
  have b := even (3*k+2)
  have c := odd k
  have d := odd (6*n)
  have e := odd (3*k+1)
  have g := even (9*k+5)
  have h := even (6*n+1)
  have i := odd (2*n)
  have j := odd (3*n)
  have l := odd (9*k+5)
  have m := odd (18*n+4)
  have p := even (27*n+7)
  have r := even (27*k+17)
  subst n
  grind

theorem allEdges (tr : claim f 2 1) (n : Nat) : BoundaryDescent.Edge f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; exact (even 1).symm
    by_cases four : n%4 = 0
    · have h := (BoundaryDescent.shrink_four f even odd (n/4)).mpr (ih _ (by omega))
      rwa [show 4*(n/4) = n by omega] at h
    have helper (k : Nat) : f (6*(2*k+1)+1) = f (2*k+1) ∧
        f (12*(2*k+1)+1) = f (12*(2*k+1)+2) := by
      have t := pair f even odd k (2*k+1) rfl
      have a := tr k
      have b := tr (4*k+2)
      have c := tr (12*k+7)
      grind
    unfold BoundaryDescent.Edge
    have cases : n=2*(n/2)+1 ∨ n=2*(2*(n/4)+1) := by omega
    rcases cases with h|h
    · exact (congrArg f (show 6*n+1 = 6*(2*(n/2)+1)+1 by omega)).trans
        ((helper (n/2)).1.trans ((congrArg f h.symm).trans (pair f even odd _ n h).1.symm))
    · have t := (helper (n/4)).2
      rw [show 6*n = 12*(2*(n/4)+1) by omega]; exact t

theorem rigidity8 (test : ∀ k, f (8*k+1) = f (3*(8*k+1)))
    (n : Nat) (pos : 0 < n) : f n = f 1 :=
  SignEdges.rigidity f even odd
    (allEdges f even odd (allOdd f even odd test)) n pos

#print axioms pair
#print axioms allEdges
#print axioms rigidity8
end TriplePath

namespace TriplePath
def C (x : Nat) := if x%2 = 0 then x/2 else 3*x+1
def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => orbit (C x) t
def hits (x : Nat) := ∃ t, orbit x t = 1
def joins (x y : Nat) := ∃ i j, orbit x i = orbit y j

theorem hitStep (x : Nat) : hits x = hits (C x) := by
  apply propext
  constructor
  · rintro ⟨_|t, h⟩
    · change x = 1 at h
      subst x
      exact ⟨2,rfl⟩
    · exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,h⟩

theorem hitOrbit (x t : Nat) : hits x = hits (orbit x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact (hitStep x).trans (ih (C x))

theorem collatz_iff :
    (∀ x, 0 < x → hits x) ↔ (∀ k, joins (24*k+3) (24*k+4)) := by
  constructor
  · intro h k
    obtain ⟨i,a⟩ := h (24*k+3) (by omega)
    obtain ⟨j,b⟩ := h (24*k+4) (by omega)
    exact ⟨i,j,a.trans b.symm⟩
  · intro h x hx
    have ev (n : Nat) : hits (2*n) = hits n := by
      exact (hitStep _).trans (congrArg hits (show C (2*n) = n by unfold C; split <;> omega))
    have od (n : Nat) : hits (2*n+1) = hits (3*n+2) := by
      rw [hitStep (2*n+1), show C (2*n+1) = 2*(3*n+2) by unfold C; split <;> omega, ev]
    have test (k : Nat) : hits (8*k+1) = hits (3*(8*k+1)) := by
      obtain ⟨i,j,e⟩ := h k
      have a := (hitOrbit _ i).trans ((congrArg hits e).trans (hitOrbit _ j).symm)
      rw [hitStep (8*k+1),show C (8*k+1) = 24*k+4 by unfold C; split <;> omega,
        show 3*(8*k+1) = 24*k+3 by omega]
      exact a.symm
    rw [rigidity8 hits ev od test x hx]
    exact ⟨0,rfl⟩
#print axioms collatz_iff
end TriplePath
