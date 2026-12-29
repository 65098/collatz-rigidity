-- Lean 4.30.0-rc2. Retain comparison profiles, strong avoidance and Rules with no extra loss.
import GuardLinkQuietGrid
import GuardLinkJumpUnified
namespace GuardLinkQuietSelect
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme GuardLinkPoolPhase
open GuardLinkJumpNetwork GuardLinkQuietGrid GuardLinkJumpBox GuardLinkJumpUnified
noncomputable section
variable {n : ℕ}
theorem select {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d) (c : E.card=4)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧ Rules f r E W d ∧
    ∃ C : Finset (Col n), n/2^100<C.card ∧
      ∀ X⊆W,∀ Y⊆W, X.Nonempty → Y.Nonempty →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆X,∃ B⊆Y,
          X.card≤2^(8*(n+1))*A.card ∧ Y.card≤2^(8*(n+1))*B.card ∧
          Grid f r E A B ∧ ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b := by
  obtain ⟨r,g,R,C,H,s,t,ord⟩ := unified a D (card_pos.mp (by omega)) p k h
  refine ⟨r,g,R,C,H,?_⟩
  intro X x Y y x0 y0
  let L := fun (w : ℕ × Arm n) (z : ℕ) => rem0 (F f w.1) w.2.1 w.2.2 (r z w.1)
  obtain ⟨A,U,B,V,P,Q,o⟩ := ForestQuietMany.many (E ×ˢ univ) X Y L
  have size : (E ×ˢ (univ : Finset (Arm n))).card=8*(n+1) := by simp [c,Arm,Col];ring
  rw [size] at P Q
  have pos {S T : Finset ℕ} (w : S.Nonempty) (q : S.card≤2^(8*(n+1))*T.card) : T.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,card_empty,mul_zero] at q
    exact (card_pos.mpr w).not_ge q
  obtain ⟨l,m⟩ := pos x0 P
  obtain ⟨z,w⟩ := pos y0 Q
  have u := x (U m)
  have v := y (V w)
  let F0 := E.orderEmbOfFin c
  have mem (i) : F0 i∈E := E.orderEmbOfFin_mem c i
  obtain ⟨S,_,b,e⟩ := ord l u z v
  obtain ⟨i,j,ne,q⟩ := ForestQuietRank.quiet p k (g l u).1 (g z v).1 S b e F0 mem
  have G : Grid f r E A B := fun i I h => o (i,h) (mem_product.mpr ⟨I,mem_univ _⟩)
  refine ⟨_,mem i,_,mem j,F0.injective.ne ne,A,U,B,V,P,Q,G,?_⟩
  intro l0 L0 z0 Z0 j0 J0 b0
  apply (ForestQuietTransfer.iffOrder p (g l0 (x (U L0))).1 (g z0 (y (V Z0))).1 (mem i) (mem j) j0 b0).mpr
  have h0 := (ForestQuietTransfer.iffOrder p (g l u).1 (g z v).1 (mem i) (mem j) j0 b0).mp (q j0 J0 b0)
  exact (G _ (mem i) (j0,b0) l0 L0 z0 Z0 l m z w).trans
    (h0.trans (G _ (mem j) (j0,b0) l0 L0 z0 Z0 l m z w).symm)
#print axioms select
end
end GuardLinkQuietSelect
