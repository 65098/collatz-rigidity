import Density
import FloorBand
import FloorTernary
namespace FloorDensity
open FloorBand
theorem necessary (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ c L : Nat, ∀ d≥L,
    2^d ≤ 4*c * CentralSupport.count d (2^d) (picked c d) ∧
    3^d ≤ (51*(4*c))^3 * CentralSupport.weight d (2^d) (picked c d) := by
  obtain ⟨c,L,g⟩ := CollatzDensity.shellDensity h
  refine ⟨c,L+9*steps c,?_⟩
  intro d p
  have r : d<2^d := Nat.lt_two_pow_self
  have u := g (2^d) (by omega)
  exact ⟨keep c d (by omega) u,FloorBand.necessary c d (by omega) u⟩

theorem convergence (small : ∀ c L : Nat, ∃ d J H : Nat, L≤d ∧
    (51*(4*c))^3 * FloorBand.window c d J H < 3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨c,L,g⟩ := necessary ⟨x,p,h⟩
  obtain ⟨d,J,H,e,f⟩ := small c L
  exact Nat.not_lt_of_ge (Nat.le_trans (g d e).2
    (Nat.mul_le_mul_left _ (comparison c d J H))) f
#print axioms necessary
#print axioms convergence
end FloorDensity

namespace FloorDensity
open FloorBand FloorTernary
theorem withFlow (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ c L : Nat, ∀ d≥L, ∀ J, 2*2^d≤3^J → 3^J≤6*2^d →
      ∀ w, Flow w J →
      2^d ≤ 8*c * CentralSupport.count d (2^d) (selected w c d J) ∧
      3^d ≤ (51*(8*c))^3 * CentralSupport.weight d (2^d) (selected w c d J) := by
  obtain ⟨c,L,g⟩ := CollatzDensity.shellDensity h
  refine ⟨c,L+9*steps c,?_⟩
  intro d p J low high w f
  have r : d<2^d := Nat.lt_two_pow_self
  have u := g (2^d) (by omega)
  exact ⟨retain w J c d (by omega) f low high u, support w J c d (by omega) f low high u⟩

theorem fromFlow (small : ∀ c L : Nat, ∃ d J w, L≤d ∧ 2*2^d≤3^J ∧ 3^J≤6*2^d ∧ Flow w J ∧
    (51*(8*c))^3 * CentralSupport.weight d (2^d) (selected w c d J) < 3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨c,L,g⟩ := withFlow ⟨x,p,h⟩
  obtain ⟨d,J,w,e,l,r,f,u⟩ := small c L
  exact Nat.not_lt_of_ge (g d e J l r w f).2 u
#print axioms withFlow
#print axioms fromFlow
end FloorDensity

namespace FloorDensity
open FloorTernary

def SparseScreen :=
  ∀ c L : Nat, ∃ d J M H w, L≤d ∧ 2*2^d≤3^J ∧ 3^J≤6*2^d ∧ Flow w J ∧
    (51*(8*c))^3 * screen w c d J M H < 3^d

theorem equivalence : SparseScreen ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro s
    apply fromFlow
    intro c L
    obtain ⟨d,J,M,H,w,p,l,h,g,a⟩ := s c L
    exact ⟨d,J,w,p,l,h,g,Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (screenBound w c d J M H)) a⟩
  · intro g c d
    have ex (i : Nat) : ∃ j, 2*2^i≤3^j ∧ 3^j≤6*2^i := by
      induction i with
      | zero => exact ⟨1,by decide⟩
      | succ i ih =>
        obtain ⟨j,a,b⟩ := ih
        rw [Nat.pow_succ]
        by_cases t : 2*(2^i*2)≤3^j
        · exact ⟨j,t,by omega⟩
        · exact ⟨j+1,by rw [Nat.pow_succ];omega,by rw [Nat.pow_succ];omega⟩
    obtain ⟨J,a,b⟩ := ex d
    let w : Nat → Nat → Nat := fun _ r => if r=0 then 1 else 0
    have f : Flow w J := by
      refine ⟨by decide,?_⟩
      intro j _ r _
      simp [w]
    obtain ⟨H,q⟩ := emptyScreen g w c d J d
    exact ⟨d,J,d,H,w,Nat.le_refl _,a,b,f,by rw [q,Nat.mul_zero];exact Nat.pow_pos (by decide)⟩

#print axioms equivalence
end FloorDensity
