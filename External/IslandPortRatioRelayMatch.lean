-- Lean 4.30.0-rc2. Adaptive choices give disjoint entire arrays.
import IslandPortRatioRelayRead
namespace IslandPortRatioRelayMatch
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
open IslandPortRatioRelayRead

def mark (b : ℕ) (D : Data n) (j : Fin (n+1)) (c : Bool) :=
  IslandPortRatioRelayRead.read b (endB n (out D j c))
def marks (b : ℕ) (D : Data n) :=
  (univ : Finset (Fin (n+1) × Bool)).image fun p => mark b D p.1 p.2
def many (n b : ℕ) := 2^b / loss n / ((n+1)*2)
theorem pack (s : Spread D V) (p : stop n≤b) (l : b≤IslandPortRatioRelayTop.top n) :
    ∃ f : ℕ → ℕ,(∀ i<many n b,f i∈V) ∧ ∀ i<many n b,∀ k<many n b,i≠k →
      ∀ j c j' c', mark b (D (f i)) j c ≠ mark b (D (f k)) j' c' := by
  have pick (U : Finset ℕ) (u : U.card≤2^b/loss n) :
      ∃ i,i∈V ∧ (marks b (D i)).card≤(n+1)*2 ∧ ∀ y∈U,∀ z∈marks b (D i), y≠z := by
    by_cases h : ∀ i∈V,∃ j c,mark b (D i) j c∈U
    · choose! j c H using h
      have v := (s (fun i => out (D i) (j i) (c i)) (fun i _ => ⟨_,_,rfl⟩)).2 b p l
      refine False.elim (v.not_ge ((Nat.mul_le_mul_right _ ((card_le_card ?_).trans u)).trans ?_))
      · intro x X; obtain ⟨i,I,rfl⟩ := mem_image.mp X;exact H i I
      rw [mul_comm];exact Nat.mul_div_le .. 
    push Not at h
    obtain ⟨i,I,e⟩ := h
    refine ⟨i,I,card_image_le.trans (by simp),?_⟩
    intro y Y z Z eq
    obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp Z
    exact e j c (eq ▸ Y)
  obtain ⟨f,H,G⟩ := ForestPoolPack.pack (fun i => marks b (D i)) (fun i => i∈V) (· ≠ ·)
    (fun _ _ e => Ne.symm e) (many n b) ((n+1)*2) (2^b/loss n)
    (by unfold many;rw [mul_comm];exact Nat.mul_div_le ..) pick
  refine ⟨f,H,?_⟩
  intro i I k K ne j c j' c'
  exact G i I k K ne _ (mem_image.mpr ⟨(j,c),mem_univ _,rfl⟩)
    _ (mem_image.mpr ⟨(j',c'),mem_univ _,rfl⟩)
theorem suffix {x y t i : ℕ} (L : Landing (2^b) x y t) (e : i≤t) :
    IslandPortRatioRelayRead.read b (run x i)=y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  apply read_eq (t:=j)
  refine ⟨by rw [←shifted];exact L.1,L.2.1,?_⟩
  intro k K;rw [←shifted];exact L.2.2 _ (by omega)
#print axioms pack
#print axioms suffix
end
end IslandPortRatioRelayMatch
