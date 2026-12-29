import Std

namespace SignEdges

variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))

include even odd

theorem left (n : Nat) (edge : f (3*n+1) = f (3*n+2)) :
    f (4*n+1) = f (2*n+1) := by
  have first := odd (2*n)
  rw [show 3*(2*n)+2 = 2*(3*n+1) by omega, even] at first
  rw [show 4*n+1 = 2*(2*n)+1 by omega, first, edge, odd n]

theorem right (n : Nat) (edge : f (6*n+4) = f (6*n+5)) :
    f (4*n+3) = f (2*n+1) := by
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega, odd (2*n+1),
    show 3*(2*n+1)+2 = 6*n+5 by omega, ← edge,
    show 6*n+4 = 2*(3*n+2) by omega, even, odd n]

theorem route0 (n : Nat)
    (a : f (6*n+1) = f (6*n+2))
    (b : f (6*(4*n+1)+1) = f (6*(4*n+1)+2))
    (c : f (6*(8*n+2)+1) = f (6*(8*n+2)+2)) :
    f (18*n+4) = f (18*n+5) := by
  have first := odd (3*n)
  have last := odd (24*n+6)
  have halve := even (9*n+2)
  have twice := even (6*n+2)
  have four := even (12*n+4)
  have next := even (24*n+7)
  have end1 := even (18*n+5)
  have end2 := even (36*n+10)
  grind

theorem route1 (n : Nat)
    (a : f (6*(4*n+2)+1) = f (6*(4*n+2)+2)) :
    f (18*n+10) = f (18*n+11) := by
  have first := odd (12*n+6)
  have halve := even (18*n+10)
  have mid := even (12*n+7)
  have last := odd (6*n+3)
  grind

theorem route2 (n : Nat)
    (a : f (6*(16*n+14)+1) = f (6*(16*n+14)+2))
    (b : f (6*(8*n+7)+1) = f (6*(8*n+7)+2)) :
    f (18*n+16) = f (18*n+17) := by
  have first := odd (48*n+42)
  have halve := even (18*n+16)
  have twice := even (36*n+32)
  have four := even (72*n+64)
  have mid := even (48*n+43)
  have next := even (24*n+22)
  have lastHalf := even (12*n+11)
  have last := odd (6*n+5)
  grind

theorem other (edge : ∀ n, f (6*n+1) = f (6*n+2)) (n : Nat) :
    f (6*n+4) = f (6*n+5) := by
  let k := n / 3
  have cases : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  rcases cases with eq | eq | eq
  · have result := route0 f even odd k (edge k) (edge _) (edge _)
    rw [show 6*n+4 = 18*k+4 by omega, show 6*n+5 = 18*k+5 by omega, result]
  · have result := route1 f even odd k (edge _)
    rw [show 6*n+4 = 18*k+10 by omega, show 6*n+5 = 18*k+11 by omega, result]
  · have result := route2 f even odd k (edge _) (edge _)
    rw [show 6*n+4 = 18*k+16 by omega, show 6*n+5 = 18*k+17 by omega, result]

theorem rigidity (edge : ∀ n, f (6*n+1) = f (6*n+2)) (n : Nat) (pos : 0 < n) :
    f n = f 1 := by
  have allEdges : ∀ j, f (3*j+1) = f (3*j+2) := by
    intro j
    have first := edge (j/2)
    have second := other f even odd edge (j/2)
    have cases : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
    rcases cases with eq | eq
    · rw [show 3*j+1 = 6*(j/2)+1 by omega, show 3*j+2 = 6*(j/2)+2 by omega, first]
    · rw [show 3*j+1 = 6*(j/2)+4 by omega, show 3*j+2 = 6*(j/2)+5 by omega, second]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n = 1
    · rw [small]
    let k := n / 4
    have cases : n = 2*(n/2) ∨ n = 4*k+1 ∨ n = 4*k+3 := by unfold k; omega
    rcases cases with eq | eq | eq
    · exact (congrArg f eq).trans ((even _).trans (ih _ (by omega) (by omega)))
    · rw [eq, left f even odd k (allEdges k)]
      apply ih <;> omega
    · rw [eq, right f even odd k (other f even odd edge k)]
      apply ih <;> omega

#print axioms route0
#print axioms route1
#print axioms route2
#print axioms rigidity

end SignEdges
