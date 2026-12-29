-- Lean 4.30.0-rc2. A centre hits O(capacity) rows across all arms together, with no per-arm factor.
import IslandPortRatioGroupCount
namespace IslandPortRatioGroupFar
open ForestGateFamily GuardDualTable GuardDualSlope IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
def radius (n L : ℕ) := tol n*capacity n L
def near (D : ℕ → Data n) (V : Finset ℕ) (L y : ℕ) :=
  V.filter fun i => ∃ z∈vals (D i),Around y z (3*radius n L)
theorem limit (p : Pool D) (s : V⊆range (sizeN n)) (L y : ℕ) :
    (near D V L y).card≤6*capacity n L+1 := by
  let T := near D V L y
  choose! z w b using fun i (I : i∈T) => (mem_filter.mp I).2
  let x := y-3*radius n L
  have box (i) (I : i∈T) : x≤z i ∧ z i≤x+tol n*(6*capacity n L) := by
    have h := b i I
    unfold Around radius at h
    unfold x radius
    rw [show tol n*(6*capacity n L)=6*(tol n*capacity n L) by ring]
    omega
  have t : 0<tol n := Nat.two_pow_pos _
  rw [←card_range (6*capacity n L+1)]
  apply card_le_card_of_injOn (fun i => (z i-x)/tol n)
  · intro i I
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right
      (Nat.sub_le_iff_le_add'.mpr (box i I).2)).trans (Nat.mul_div_cancel_left _ t).le))
  intro i I j J e
  change (z i-x)/tol n=(z j-x)/tol n at e
  have u := Nat.mod_add_div (z i-x) (tol n)
  rw [e] at u
  have := Nat.mod_add_div (z j-x) (tol n)
  have := Nat.mod_lt (z i-x) t
  have := Nat.mod_lt (z j-x) t
  have := (box i I).1
  have := (box j J).1
  by_contra ne
  have h : Around (z i) (z j) (tol n) := by unfold Around;omega
  obtain ⟨⟨l,c⟩,_,e1⟩ := mem_image.mp (w i I)
  obtain ⟨⟨m,d⟩,_,e2⟩ := mem_image.mp (w j J)
  rw [←e1,←e2] at h
  exact p.2 i (mem_range.mp (s (mem_filter.mp I).1)) j (mem_range.mp (s (mem_filter.mp J).1))
    ne l c m d h
def Far (D : ℕ → Data n) (V : Finset ℕ) (L q : ℕ) :=
  ∃ f : ℕ → ℕ,(∀ i<q,f i∈V) ∧ ∀ i<q,∀ j<q,i≠j →
    ∀ l b k c,¬Around (out (D (f i)) l b) (out (D (f j)) k c) (3*radius n L)
theorem far (p : Pool D) (s : V⊆range (sizeN n)) {q : ℕ}
    (cost : q*((n+1)*2)*(6*capacity n L+1)<V.card) : Far D V L q := by
  have pick (U : Finset ℕ) (u : U.card≤q*((n+1)*2)) :
      ∃ i,i∈V ∧ (vals (D i)).card≤(n+1)*2 ∧ ∀ y∈U,∀ z∈vals (D i),¬Around y z (3*radius n L) := by
    have l : (U.biUnion (near D V L)).card<V.card :=
      lt_of_le_of_lt (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun y _ =>
        limit p s L y)).trans (by rw [smul_eq_mul];exact Nat.mul_le_mul_right _ u))) cost
    obtain ⟨i,I,h⟩ := not_subset.mp (show ¬V⊆U.biUnion (near D V L) from fun e => l.not_ge (card_le_card e))
    exact ⟨i,I,card_image_le.trans (by simp),fun y Y z Z e =>
      h (mem_biUnion.mpr ⟨y,Y,mem_filter.mpr ⟨I,z,Z,e⟩⟩)⟩
  obtain ⟨f,g,d⟩ := ForestPoolPack.pack (fun i => vals (D i)) (fun i => i∈V)
    (fun y z => ¬Around y z (3*radius n L)) (fun _ _ h b => h ⟨b.2,b.1⟩)
    q ((n+1)*2) _ le_rfl pick
  exact ⟨f,g,fun i I j J e l b k c => d i I j J e _
    (mem_image.mpr ⟨(l,b),mem_univ _,rfl⟩) _ (mem_image.mpr ⟨(k,c),mem_univ _,rfl⟩)⟩
#print axioms far
end
end IslandPortRatioGroupFar
