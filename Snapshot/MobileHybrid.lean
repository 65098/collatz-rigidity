import MobileLedger
import Proofs.FlowCover
namespace MobileHybrid
open CrossScale Clock24 ChargeLanding FloorVisits OddCharge LandingTile
open FloorUnion FloorBand FloorTernary WordClasses CentralSupport FoldShell WordCover
open Classical MobileLedger

theorem witness (d : Nat) (f : Key → Nat) (p : weight d (2^d) f ≠ 0) :
    ∃ v, f v ≠ 0 := by
  apply Classical.byContradiction
  intro e
  apply p
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    have u : f v=0 := Classical.byContradiction (fun h => e ⟨v,h⟩)
    rw [total,u,Nat.zero_mul,Nat.zero_add,ih]

theorem hybrid (B z q W : Nat → Nat) (m d c J a : Nat)
    (l : List FlowCover.Cell) (ne : l≠[])
    (p : 9*steps c ≤ d) (low : 2*2^d ≤ 3^J) (high : 3^J ≤ 6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (size : ∀ j<m, q j*(2*2^d)<(3*B j+4)*W j)
    (cap : ∀ j<m, 2*q j≤3*B j+4)
    (small : 4*(8*c)*bill W m ≤ 2^d)
    (cheap : 48*c*FlowCover.tree J l 0 0 < 3^J)
    (h : 2^d ≤ c * sum (FloorRoot.indicator a) (2^d) (2^d)) :
    ∃ i<2^d, Core (radius d (steps c)) (9*steps c) (2^d+i) ∧
      ¬FlowCover.Covered J l (2^d+i) ∧
      cost d (odds (2^d+i) d) ≤ 2*c*d ∧ FloorRoot.Hits a (run (2^d+i) d) ∧
      ∀ j<m, ¬label (B j) (z j) (q j) d (key d (2^d+i)) := by
  let w := FlowCover.tree J l
  let f := FloorRoot.single a w c d J
  have u := rootSweep B z q W m d c J a w p (FlowCover.flow J l ne) low high big size small h
  have nz : weight d (2^d) (both B z q m d f) ≠ 0 := by
    intro e
    unfold f w at e
    unfold w at u
    rw [e,Nat.mul_zero] at u
    exact Nat.not_le_of_gt (Nat.pow_pos (by decide)) u
  obtain ⟨v,r⟩ := witness _ _ nz
  have t : f v ≠ 0 := by
    unfold both rest at r
    split at r
    · omega
    split at r
    · omega
    exact r
  unfold f FloorRoot.single at t
  split at t
  next g =>
    obtain ⟨i,b,⟨k,e⟩,y⟩ := g
    subst v
    have nc : ¬ FlowCover.Covered J l (2^d+i) := fun b => e (FlowCover.hot cheap b)
    unfold FloorRoot.atRoot at t
    split at t
    next s =>
      exact ⟨i,b,k,nc,s.1,s.2,MobileLedger.miss (by omega) (by omega) cap r⟩
    · omega
  · omega
#print axioms hybrid
end MobileHybrid
