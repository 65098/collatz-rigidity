-- Lean 4.30.0-rc2. Actual endpoint separation at both scales.
import IslandPortRatioGroupLink
namespace IslandPortRatioGroupTree
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
open IslandPortRatioGroupLink IslandPortRatioGroupCount
def ApartCells {α : Type} (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → α) (L q : ℕ) :=
  ∃ f : ℕ → ℕ,(∀ i<q,f i∈V) ∧ ∀ i<q,∀ j<q,i≠j →
    F (f i)≠F (f j) ∧ ∀ x∈V,F x=F (f i) → ∀ y∈V,F y=F (f j) →
      ∀ l b k c,¬Around (out (D x) l b) (out (D y) k c) (radius n L)
theorem lift {α : Type} {H : ℕ → α} {q : ℕ} (u : Linked D V H L) (h : Far D V L q) :
    ApartCells D V H L q := by
  obtain ⟨f,g,d⟩ := h
  refine ⟨f,g,?_⟩
  intro i I j J ne
  constructor
  · intro e
    apply d i I j J ne 0 false 0 false
    have x := u _ (g i I) _ (g j J) e 0 false
    have y := u _ (g j J) _ (g i I) e.symm 0 false
    unfold Around;unfold GuardDualSlope.out GuardLinkFlowReal.out at *;omega
  intro x X e y Y w l b k c h0
  apply d i I j J ne l b k c
  have r := u x X _ (g i I) e l b
  have s := u _ (g i I) x X e.symm l b
  have t := u y Y _ (g j J) w k c
  have v := u _ (g j J) y Y w.symm k c
  unfold Around at *;unfold GuardDualSlope.out GuardLinkFlowReal.out at *
  omega
def Tree (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) (G : ℕ → Rest n) :=
  ApartCells D V F (low n) (2^(792*height n/1000)) ∧
  ∀ x∈V.image F,ApartCells D (cell V F x) (fun i => (F i,G i)) (GuardLinkMergeArm.low n)
    (2^(116*height n/1000))
theorem price {q : ℕ} (a : 2^128≤n) (L : ℕ) :
    2^q*((n+1)*2)*(6*capacity n L+1)≤2^(q+(E n+1)+(height n-L-g n+5+3)) := by
  have w : 6*capacity n L+1≤2^(height n-L-g n+5+3) := by
    rw [pow_add _ _ 3]
    unfold capacity
    have := Nat.two_pow_pos (height n-L-g n+5);omega
  rw [pow_add 2 (q+_),pow_add 2 q,pow_succ 2 (E n)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (bounds a).2.2)) w
theorem tree (a : 2^128≤n) (p : Pool D) (h : Structure D V F G) : Tree D V F G := by
  obtain ⟨u,v⟩ := link a p h
  have t := (StripPoolRates.room a).1
  have d := (bounds a).1
  constructor
  · apply lift u
    apply far p h.1
    apply lt_of_le_of_lt (price a _)
    have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have r := (Nat.mul_le_mul_left _ f).trans_lt h.2.1
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    rw [←pow_succ']
    apply lt_of_le_of_lt _ (show sizeN n<2*V.card by omega)
    apply le_trans _ (many a)
    apply Nat.pow_le_pow_right (by decide)
    unfold low g;omega
  intro x X
  obtain ⟨i,I,rfl⟩ := mem_image.mp X
  have s : cell V F (F i)⊆V := fun _ J => (IslandPortRatioGroupTrim.mem.mp J).1
  apply lift (fun j J k K => v j (s J) k (s K))
  apply far p (s.trans h.1)
  apply lt_of_le_of_lt (price a _) 
  apply lt_of_le_of_lt _ (h.2.2.2.1 i I).1
  unfold big
  apply Nat.pow_le_pow_right (by decide)
  unfold GuardLinkMergeArm.low g;omega
#print axioms tree
end
end IslandPortRatioGroupTree
