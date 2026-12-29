-- Lean 4.30.0-rc2. Retain Rules and select extrema jointly for all word pairs.
import GuardLinkJumpRank
import GuardLinkJumpComponent
namespace GuardLinkJumpUnified
open GuardLinkJumpRank GuardLinkJumpExtreme GuardLinkJumpNetwork
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical StripTriStamp GuardLinkJumpChain
noncomputable section
variable {n : ℕ}
theorem unified {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d) (ne : E.Nonempty)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    Rules f r E W d ∧
    ∃ C : Finset (Col n), n/2^100<C.card ∧ ∃ s t, OrderData f r E W C s t := by
  obtain ⟨r,g,T⟩ := batch p k h
  obtain ⟨o,e⟩ := ne
  obtain ⟨C,c,L⟩ := wide a (p o e) D
  choose lo S0 u0 using fun x y => exists_min_image E (gapAt f r x y) (show E.Nonempty from ⟨o,e⟩)
  choose hi H0 v0 using fun x y => exists_max_image E (gapAt f r x y) (show E.Nonempty from ⟨o,e⟩)
  refine ⟨r,g,T,C,c,lo,hi,?_⟩
  intro x X y Y
  let z := gapAt f r x y
  let s := lo x y
  let t := hi x y
  have S : s∈E := S0 x y
  have H : t∈E := H0 x y
  have u := u0 x y
  have v := v0 x y
  refine ⟨S,H,fun i I => ⟨u i I,v i I⟩,?_⟩
  intro i I q Q b j J B l M
  let A := fun m j => slot (F f m) (r x m) (r y m) j b
  have eq (m) (N : m∈E) (j : Col n) : A m j=A o j :=
    pinned (k m N o e) ((g x X).1.2 m N o e j b) ((g y Y).1.2 m N o e j b)
  have toProj (m) (N : m∈E) (w) (K : w∈E) (j : Col n) :
      jumps f r x y m w j b ↔ proj (A o j) (z m)≠proj (A o j) (z w) := by
    change (proj (A m j) (z m)≠proj (A w j) (z w)) ↔ _
    rw [eq m N,eq w K]
  have R := (toProj s S t H j).mpr
    (inside (mono _) (u i I) (v i I) (u q Q) (v q Q) ((toProj i I q Q j).mp B))
  obtain ⟨U,V,P0,Q0,G,F0⟩ := L j J l M b (r x o) (r y o)
  have check (m) (N : m∈E) (w) (K : w∈E) (b0 : jumps f r x y m w j b) :
      jumps f r x y m w l b ↔ V*(A o l).Y=U*(A o j).Y := by
    have h0 : ratio (A m j) (A m l) U V := by rw [eq m N,eq m N]; exact G
    rw [←eq m N l,←eq m N j]
    exact T m N w K x X y Y j b l b b0 U V P0 Q0 h0 F0
  exact (check i I q Q B).trans (check s S t H R).symm
#print axioms unified
end
end GuardLinkJumpUnified
