import Proofs.IslandGap
import AdjacentBand

namespace IslandHeight
open CrossScale Clock24 AdjacentSmall IslandGap

/-- The ordering is fixed by the odd counts before the extra clocks are chosen. -/
def Ordered (R t x y : Nat) : Prop :=
  odds x t + R < odds y t ∧
  ∀ r i j : Nat, r+i+j ≤ R → 3^r * run x (t+i) ≤ run y (t+j)

theorem edge {R t b : Nat} (l : 2^t ≤ b) (g : R < gap b t) :
    Ordered R t b (b+1) ∨ Ordered R t (b+1) b := by
  unfold gap at g
  by_cases e : odds b t ≤ odds (b+1) t
  · left
    refine ⟨by omega, ?_⟩
    intro r i j h
    exact AdjacentBand.skew l (Nat.le_refl _) (by omega) (by omega) (by omega)
  · right
    refine ⟨by omega, ?_⟩
    intro r i j h
    exact AdjacentBand.skew l (by omega) (Nat.le_refl _) (Nat.le_refl _) (by omega)

theorem directions {R m x : Nat} (w : Wide R m x) (l : 2^m ≤ x) :
    (Ordered R (m+1) (2*x) (2*x+1) ∨ Ordered R (m+1) (2*x+1) (2*x)) ∧
    (Ordered R (m+1) (2*x+1) (2*x+2) ∨ Ordered R (m+1) (2*x+2) (2*x+1)) := by
  have h : 2^(m+1) ≤ 2*x := by rw [Nat.pow_succ']; omega
  exact ⟨edge h w.1, edge (by omega) w.2⟩

def Separated (r a b : Nat) : Prop := 3^r*a ≤ b ∨ 3^r*b ≤ a

/-- Both outer arms use clock i and the middle arm uses clock j. -/
theorem height {R m x r i j : Nat} (w : Wide R m x) (l : 2^m ≤ x) (h : r+i+j ≤ R) :
    Separated r (run (2*x) (m+1+i)) (run (2*x+1) (m+1+j)) ∧
    Separated r (run (2*x+2) (m+1+i)) (run (2*x+1) (m+1+j)) := by
  obtain ⟨a,b⟩ := directions w l
  constructor
  · rcases a with u | u
    · exact Or.inl (u.2 r i j h)
    · exact Or.inr (u.2 r j i (by omega))
  · rcases b with u | u
    · exact Or.inr (u.2 r j i (by omega))
    · exact Or.inl (u.2 r i j h)

end IslandHeight
