-- Lean 4.30.0-rc2. Near-full nested partition and independent two-scale early separation.
import IslandPortRatioGroupDelay
namespace IslandPortRatioGroupResult
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
open IslandPortRatioGroupTree IslandPortRatioFutureAvoid IslandPortRatioGroupCount
open IslandPortRatioGroupDelay Filter GateTest IslandPortRatioDirectDigits
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
def Independent {α : Type} (D : ℕ → Data n) (V : Finset ℕ) (H : ℕ → α) (L q k : ℕ) :=
  ∃ f : ℕ → ℕ,(∀ i<q,f i∈V) ∧ ∀ i<q,∀ j<q,i≠j →
    H (f i)≠H (f j) ∧ ∀ x∈V,H x=H (f i) → ∀ y∈V,H y=H (f j) →
      ∀ l b m c,¬Around (out (D x) l b) (out (D y) m c) (radius n L) ∧
        ∀ t,100*t≤k*height n → run (out (D x) l b) t≠run (out (D y) m c) t
theorem independent {α : Type} {H : ℕ → α} {q k : ℕ}
    (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i)) (s : V⊆range (sizeN n))
    (h : ApartCells D V H L q)
    (e : L=low n ∧ k=99 ∨ L=GuardLinkMergeArm.low n ∧ k=42) : Independent D V H L q k := by
  obtain ⟨f,g,d⟩ := h
  refine ⟨f,g,?_⟩
  intro i I j J ne
  refine ⟨(d i I j J ne).1,?_⟩
  intro x X u y Y v l b m c
  have w := (d i I j J ne).2 x X u y Y v l b m c
  refine ⟨w,?_⟩
  intro t T
  have A := mem_range.mp (s X)
  have B := mem_range.mp (s Y)
  apply apart a _ (StripPoolFour.inside a (o.1 x A).1 l b) (StripPoolFour.inside a (o.1 y B).1 m c)
    (r x A l b) (r y B m c) w
  rcases e with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact Or.inl ⟨p,T⟩
  exact Or.inr ⟨p,T⟩
def Groups (D : ℕ → Data n) :=
  ∃ V F G, Structure D V F G ∧ Counts V F G ∧
    Independent D V F (low n) (2^(792*height n/1000)) 99 ∧
    ∀ x∈V.image F,Independent D (cell V F x) (fun i => (F i,G i)) (GuardLinkMergeArm.low n)
      (2^(116*height n/1000)) 42
theorem groups (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i)) : Groups D := by
  obtain ⟨V,F,G,h⟩ := layer a o r
  obtain ⟨u,v⟩ := tree a o h
  refine ⟨V,F,G,h,IslandPortRatioGroupCount.count a o h,
    independent a o r h.1 u (Or.inl ⟨rfl,rfl⟩),?_⟩
  intro x X
  exact independent a o r (fun _ I => h.1 (IslandPortRatioGroupTrim.mem.mp I).1)
    (v x X) (Or.inr ⟨rfl,rfl⟩)
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      IslandPortRatioFutureMenu.Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧
        (∀ i<sizeN n,Stable (D i)) ∧ Digits D k ∧ Groups D := by
  apply (IslandPortRatioFutureMenu.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d⟩
  exact ⟨a,k,b,p,q,e,D,o,h,d,groups a.1 o h⟩
#print axioms forced
end
end IslandPortRatioGroupResult
