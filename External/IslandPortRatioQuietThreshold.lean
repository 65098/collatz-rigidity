-- Lean 4.30.0-rc2. On a Grid with hot i, cold j iff potential values separate.
import IslandPortRatioQuietExact
import ForestQuietLex
import GuardLinkQuietActive
namespace IslandPortRatioQuietThreshold
open IslandPortRatioPalette ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind GuardLinkJumpBox
open GuardLinkJumpNetwork GuardLinkQuietOrder GuardLinkQuietGrid GuardLinkQuietActive
open Finset Classical IslandPortRatioQuietCut IslandPortRatioQuietRange IslandPortRatioQuietExact
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a m : ℕ} {i j : Arm n}
def Above (L : ℕ → ℤ) (A B : Finset ℕ) :=
  ∃ z : ℤ,(∀ x∈A,z≤L x) ∧ ∀ y∈B,L y<z
theorem threshold (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (M : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i) :
    let L := potential f r a O T w i j
    ¬Hot f r E A B j ↔ Above L A B ∨ Above L B A := by
  intro L
  have test (x) (X : x∈A) (y) (Y : y∈B) (m) (U : m∈E) :
      less f r m j x y ↔ L y<L x ∨ (L x=L y ∧ less f r m i x y) :=
    ForestQuietLex.order p g k R M U l b c (u X) (v Y) (every p g u v H X Y h)
  have eq (x) (X : x∈A) (y) (Y : y∈B) :
      active f r E j x y ↔ L x=L y := by
    constructor
    · intro Z
      exact conserved g k R M l b c ⟨u X,v Y,every p g u v H X Y h,Z⟩
    intro e
    obtain ⟨s,S,t,U,z⟩ := every p g u v H X Y h
    refine ⟨s,S,t,U,?_⟩
    intro w
    have J : less f r s j x y ↔ less f r t j x y :=
      (ForestQuietTransfer.iffOrder p (g x (u X)) (g y (v Y)) S U j.1 j.2).mp (fun t => t w)
    rw [test _ X _ Y _ S,test _ X _ Y _ U,e] at J
    exact (ForestQuietTransfer.iffOrder p (g x (u X)) (g y (v Y)) S U i.1 i.2).mpr
      (by simpa using J) z
  constructor
  · intro cold
    have diff (x) (X : x∈A) (y) (Y : y∈B) : L x≠L y :=
      fun e => cold ⟨x,X,y,Y,(eq x X y Y).mpr e⟩
    obtain ⟨x,X,y,Y,_⟩ := h
    obtain ⟨s,S,z⟩ := exists_min_image A L ⟨x,X⟩
    obtain ⟨t,U,w⟩ := exists_min_image B L ⟨y,Y⟩
    by_cases D : less f r a j x y
    · left
      refine ⟨L s,z,fun q Q => ?_⟩
      exact ((test s S q Q a M).mp ((H a M j x X y Y s S q Q).mp D)).resolve_right
        (fun e => diff s S q Q e.1)
    right
    refine ⟨L t,w,fun q Q => ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt (fun e => D ((H a M j x X y Y q Q t U).mpr
      ((test q Q t U a M).mpr (Or.inl e))))) (diff q Q t U)
  rintro (⟨z,s,t⟩|⟨z,s,t⟩) ⟨x,X,y,Y,e⟩
  · exact (lt_of_lt_of_le (t y Y) (s x X)).ne ((eq x X y Y).mp e).symm
  exact (lt_of_lt_of_le (t x X) (s y Y)).ne ((eq x X y Y).mp e)
#print axioms threshold
end
end IslandPortRatioQuietThreshold
