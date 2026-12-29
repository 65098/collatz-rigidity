-- Lean 4.19 (project) and 4.30.0-rc2 (external bridge).
import MobileLedger
import Proofs.FlowCover

namespace RootLedger
open CrossScale Clock24 ChargeLanding FloorRoot FloorUnion FloorTernary FloorBand
open WordClasses CentralSupport WordCover OddCharge MobileLedger
open Classical

def Distinct (a : Nat) := ∀ i j, run a i=run a j → i=j

-- Root-hitting version of ClockEscape.deficitCap. No periodicity assumption
-- unless excluding the synchronous relation.
theorem cap {a b i u t : Nat} (hit : run b i=a) (e : run b t=run a u) :
    run a t=run a (u+i) := by
  rw [← hit] -- replace both occurrences, then restore the right side
  conv => rhs; rw [hit,shifted,← e,← shifted]
  rw [← shifted,Nat.add_comm]

theorem positive {a b : Nat} (free : Distinct a) (h : Hits a b) (ne : a≠b)
    (t u : Nat) (e : run b t=run a u) : u<t := by
  obtain ⟨i,p⟩ := h
  have r := free _ _ (cap p e)
  have l : i≠0 := by intro g;rw [g,run] at p;exact ne p.symm
  omega

-- Every candidate meets BOTH restrictions at the same dyadic source.
def Survivor (a c d J : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat)
    (m : Nat) (v : Key) :=
  (∃ i<2^d, Core (radius d (steps c)) (9*steps c) (2^d+i) ∧
    ¬ FlowCover.Covered J l (2^d+i) ∧ key d (2^d+i)=v) ∧
  cost d v.2 ≤ 2*c*d ∧ Hits a v.1 ∧
  (∀ j<m, ¬label (B j) (z j) (q j) d v) ∧
  (Distinct a → ∀ t u, run v.1 t=run a u → u<t) ∧
  (Minimum a → ¬GateTest.Converges v.1 ∧ ∀ i, a≤run v.1 i)

theorem unpack (a c d J : Nat) (l : List FlowCover.Cell) (B z q : Nat → Nat)
    (m : Nat) (v : Key) (pa : 0<a)
    (cheap : 48*c*FlowCover.tree J l 0 0 < 3^J)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (cl : ∀ j<m, 2*q j≤3*B j+4)
    (p : both B z q m d (single a (FlowCover.tree J l) c d J) v ≠ 0) :
    Survivor a c d J l B z q m v := by
  have r : single a (FlowCover.tree J l) c d J v ≠ 0 := by
    unfold both rest at p
    split at p
    · omega
    split at p
    · omega
    exact p
  unfold single at r
  split at r
  next g =>
    obtain ⟨i,lo,⟨floor,h⟩,e⟩ := g
    have g1 : cost d v.2 ≤ 2*c*d ∧ Hits a v.1 := by
      unfold atRoot at r
      split at r
      · assumption
      · omega
    have low : 2^v.2≤v.1 := by
      rw [← e]
      exact FloorVisits.early (Nat.le_add_right _ _) (Nat.le_refl d)
    have b := big v.2 g1.1
    have gt : 0<v.2 := by
      by_cases u : v.2=0
      · rw [u,Nat.pow_zero] at b;omega
      · omega
    refine ⟨⟨i,lo,floor,fun y => h (FlowCover.hot cheap y),e⟩,g1.1,g1.2,?_,
      fun f => positive f g1.2 (by omega),?_⟩
    · rw [← e] at p ⊢
      exact MobileLedger.miss (Nat.le_add_right _ _) (by omega) cl p
    · intro t
      apply outside t g1.2
      rw [← e] at gt ⊢
      exact unitAfter gt
  · omega

theorem lower (a c d J m : Nat) (l : List FlowCover.Cell) (B z q W : Nat → Nat)
    (pa : 0<a) (p : 9*steps c≤d) (low : 2*2^d≤3^J) (high : 3^J≤6*2^d)
    (big : ∀ s, cost d s≤2*c*d → a<2^s)
    (ne : l≠[]) (cheap : 48*c*FlowCover.tree J l 0 0 < 3^J)
    (cl : ∀ j<m, 2*q j≤3*B j+4)
    (size : ∀ j<m, q j*(2*2^d)<(3*B j+4)*W j)
    (small : 4*(8*c)*bill W m ≤ 2^d)
    (h : 2^d ≤ c * FoldShell.sum (indicator a) (2^d) (2^d)) :
    3^d ≤ (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
      (fun v => bit (Survivor a c d J l B z q m v)) := by
  apply Nat.le_trans (rootSweep B z q W m d c J a _ p (FlowCover.flow _ _ ne)
    low high big size small h)
  apply Nat.mul_le_mul_left
  unfold CentralSupport.weight
  generalize keys d (2^d) (2^d) = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons v ks ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    by_cases t : both B z q m d (single a (FlowCover.tree J l) c d J) v=0
    · rw [t];omega
    · have u := unpack a c d J l B z q m v pa cheap big cl t
      simp only [bit,if_pos u]
      unfold both rest single atRoot
      split <;> (first | omega | split <;> (first | omega | split <;> (first | omega | split <;> omega)))

#print axioms unpack
#print axioms lower
end RootLedger
