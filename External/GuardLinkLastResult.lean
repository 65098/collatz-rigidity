-- Lean 4.30.0-rc2. The same delayed rows have many parity disagreements on every last segment.
import GuardLinkLastChoice
namespace GuardLinkLastResult
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open IslandPortRatioFutureJoint IslandPortRatioFutureSync Filter GateTest
open GuardLinkLastBall GuardLinkLastMass
variable {n : ℕ} {D : ℕ → Data n}

def Diff (n x y : ℕ) := (range (len n)).filter fun r =>
  run x (start n+r)%2≠run y (start n+r)%2

theorem different {x y : ℕ} (e : ¬near n (run x (start n)) (run y (start n))) :
    GuardLinkLastBall.gap n<(Diff n x y).card := by
  let A := (range (len n)).filter fun r =>
    run (run y (start n)) r%2=run (run x (start n)) r%2
  have h : A.card+GuardLinkLastBall.gap n<len n := lt_of_not_ge e
  have t : Diff n x y=range (len n) \ A := by
    ext i
    simp only [Diff,A,mem_filter,Clock24.shifted]
    grind
  rw [t,card_sdiff_of_subset (show A⊆range (len n) from filter_subset ..),card_range]
  omega

theorem delay {x y t : ℕ} (v : t≤start n+GuardLinkLastBall.gap n) (h : GuardLinkLastBall.gap n<(Diff n x y).card) :
    run x t≠run y t := by
  intro e
  have w : Diff n x y ⊆ range (GuardLinkLastBall.gap n) := by
    intro i I
    apply mem_range.mpr
    by_contra! b
    have u : t≤start n+i := by omega
    have q := (mem_filter.mp I).2
    rw [←Nat.add_sub_of_le u,shifted,shifted y,e] at q
    exact q rfl
  exact h.not_ge ((card_le_card w).trans_eq (card_range _))

def Last (D : ℕ → Data n) :=
  ∃ U⊆range (sizeN n),2^(height n/10000)<U.card ∧ Opposite D U ∧
    (∀ l c,∀ t≤start n+GuardLinkLastBall.gap n,Set.InjOn (fun i => run (out (D i) l c) t) U) ∧
    (∀ i∈U,∀ k∈U,i≠k → ∀ l c,GuardLinkLastBall.gap n<(Diff n (out (D i) l c) (out (D k) l c)).card) ∧
    ∀ i∈U,∀ j∈U,∀ l c,∀ t≥height n,
      run (out (D i) l c) t=run (out (D j) l c) t ∧
      odds (out (D i) l c) t=odds (out (D j) l c) t

theorem late (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (h : Joint D) : Last D := by
  obtain ⟨V,s,d,o,T,b,_,e,_⟩ := h
  have small (j : Fin (n+1) × Bool) (i) (_I : i∈V) :=
    GuardLinkLastMass.mass a p r s j (fun k K m M => e k K m M j.1 j.2 _ (b j.1 j.2).2) (state D j i)
  obtain ⟨U,u,g,z⟩ := GuardLinkLastChoice.select V (state D) n _ _ small ((GuardLinkLastMass.price a).trans_lt d)
  have m (i) (I : i∈U) (k) (K : k∈U) (ne : i≠k) (l) (c) :
      GuardLinkLastBall.gap n<(Diff n (out (D i) l c) (out (D k) l c)).card :=
    different (z i I k K ne (l,c))
  refine ⟨U,u.trans s,g,fun i I j J => o i (u I) j (u J),?_,m,?_⟩
  · intro l c t v i I j J eq
    by_contra ne
    exact delay v (m i I j J ne l c) eq
  intro i I j J l c y Y
  exact e i (u I) j (u J) l c _ ((b l c).2.trans Y)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ Joint D ∧ Last D := by
  apply (IslandPortRatioFutureJoint.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,j⟩
  exact ⟨D,p,j,late a.1 p r j⟩
#print axioms forced
end GuardLinkLastResult
