import SignEdges

namespace BoundaryDescent

variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))

def Edge (label : Nat → α) (index : Nat) : Prop :=
  label (6*index+1) = label (6*index+2)

include even odd

theorem shrink_four (k : Nat) : Edge f (4*k) ↔ Edge f (3*k) := by
  unfold Edge
  have first := odd (12*k)
  have second := even (18*k+1)
  have third := even (12*k+1)
  have last := odd (6*k)
  grind

theorem shrink_eight (k : Nat) : Edge f (8*k+3) ↔ Edge f (3*k+1) := by
  unfold Edge
  have first := odd (24*k+9)
  have second := odd (36*k+14)
  have third := even (54*k+22)
  have fourth := even (27*k+11)
  have fifth := odd (9*k+3)
  have sixth := even (24*k+10)
  have seventh := even (12*k+5)
  have last := odd (6*k+2)
  grind

theorem prefix_cover (n : Nat) (edges : ∀ j < n, Edge f j)
    (x : Nat) (pos : 0 < x) (small : 2*x < 3*n) : f x = f 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases tiny : x = 1
    · rw [tiny]
    by_cases parity : x % 2 = 0
    · have eq : x = 2*(x/2) := by omega
      exact (congrArg f eq).trans ((even _).trans (ih _ (by omega) (by omega) (by omega)))
    by_cases easy : x % 4 = 1
    · let k := x/4
      have eq : x = 4*k+1 := by unfold k; omega
      have step := odd (2*k)
      rw [show 2*(2*k)+1 = x by omega, show 3*(2*k)+2 = 2*(3*k+1) by omega, even] at step
      exact step.trans (ih _ (by omega) (by omega) (by omega))
    let k := x/12
    have cases : x = 12*k+3 ∨ x = 12*k+7 ∨ x = 12*k+11 := by unfold k; omega
    rcases cases with eq | eq | eq
    · have mid := SignEdges.route0 f even odd k (edges k (by omega))
        (edges (4*k+1) (by omega)) (edges (8*k+2) (by omega))
      have bridge := SignEdges.right f even odd (3*k) (by
        rw [show 6*(3*k)+4 = 18*k+4 by omega, show 6*(3*k)+5 = 18*k+5 by omega]; exact mid)
      rw [show 4*(3*k)+3 = x by omega] at bridge
      exact bridge.trans (ih _ (by omega) (by omega) (by omega))
    · have mid := SignEdges.route1 f even odd k (edges (4*k+2) (by omega))
      have bridge := SignEdges.right f even odd (3*k+1) (by
        rw [show 6*(3*k+1)+4 = 18*k+10 by omega, show 6*(3*k+1)+5 = 18*k+11 by omega]; exact mid)
      rw [show 4*(3*k+1)+3 = x by omega] at bridge
      exact bridge.trans (ih _ (by omega) (by omega) (by omega))
    · have step := odd (4*k+3)
      rw [show 3*(4*k+3)+2 = x by omega] at step
      exact step.symm.trans (ih _ (by omega) (by omega) (by omega))

theorem descent (n : Nat) (bad : ¬ Edge f n)
    (a b : Nat) (apos : 0 < a) (bpos : 0 < b)
    (asmall : 2*a < 3*n) (bsmall : 2*b < 3*n)
    (first : f (6*n+1) = f a) (second : f (6*n+2) = f b) :
    ∃ j < n, ¬ Edge f j := by
  apply Classical.byContradiction
  intro no
  have edges : ∀ j < n, Edge f j := by
    intro j lt
    apply Classical.byContradiction
    intro diff
    exact no ⟨j, lt, diff⟩
  exact bad (first.trans ((prefix_cover f even odd n edges a apos asmall).trans
    ((prefix_cover f even odd n edges b bpos bsmall).symm.trans second.symm)))

theorem least_edge_residues (n : Nat) (bad : ¬ Edge f n)
    (prior : ∀ j < n, Edge f j) :
    n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  have nonzero : n ≠ 0 := by
    intro eq
    subst n
    exact bad (even 1).symm
  by_cases four : n % 4 = 0
  · have eq : 4*(n/4) = n := by omega
    have step := (shrink_four f even odd (n/4)).mpr (prior _ (by omega))
    rw [eq] at step
    exact False.elim (bad step)
  by_cases eight : n % 8 = 3
  · have eq : 8*(n/8)+3 = n := by omega
    have step := (shrink_eight f even odd (n/8)).mpr (prior _ (by omega))
    rw [eq] at step
    exact False.elim (bad step)
  omega

theorem least_edge_odd (n : Nat) (bad : ¬ Edge f n)
    (prior : ∀ j < n, Edge f j) (large : 1 < n) (parity : n % 2 = 1) :
    f (6*n+1) ≠ f 1 := by
  let k := n/2
  have eq : n = 2*k+1 := by unfold k; omega
  have smaller : f (6*n+2) = f 1 := by
    rw [show 6*n+2 = 2*(2*(3*k+2)) by omega, even, even, ← odd k]
    exact prefix_cover f even odd n prior _ (by omega) (by omega)
  intro reaches
  exact bad (reaches.trans smaller.symm)

#print axioms least_edge_odd
#print axioms least_edge_residues
#print axioms shrink_four
#print axioms shrink_eight
#print axioms prefix_cover
#print axioms descent

end BoundaryDescent
