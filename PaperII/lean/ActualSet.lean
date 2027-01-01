import Mathlib.Tactic
import Q3Closed

namespace ActualSet
open Finset Q3Column
variable {I : Type} [Fintype I] [DecidableEq I]
def points (a q : I → ℕ) (v : I → Finset ℕ) :=
  univ.biUnion fun i => (v i).image fun j => q i * 3^(a i+j)

def products (T : Finset ℕ) := T.powerset.image (fun S => ∏ n ∈ S, n)

omit [Fintype I] in
theorem column_eq {a q : I → ℕ} (H : Private q) {i k : I} {j l : ℕ}
    (e : q i * 3^(a i+j) = q k * 3^(a k+l)) : i = k := by
  obtain ⟨p,pr,nt,dv,o⟩ := H.2 i
  have d : p ∣ q k * 3^(a k+l) := e ▸ dvd_mul_of_dvd_left dv _
  by_contra h
  exact (pr.dvd_mul.mp d).elim (o k (Ne.symm h)) (fun u => nt (pr.dvd_of_dvd_pow u))

theorem value_eq (a q : I → ℕ) (H : Private q) (v : I → Finset ℕ) :
    (∏ n ∈ points a q v, n) = ∏ i, ∏ j ∈ v i, q i * 3^(a i+j) := by
  unfold points
  rw [prod_biUnion]
  · apply prod_congr rfl
    intro i _
    apply prod_image
    intro j _ l _ e
    have eq := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (H.1 i)) e
    exact Nat.add_left_cancel (Nat.pow_right_injective (by decide : 2 ≤ 3) eq)
  · intro i _ k _ ne
    apply disjoint_left.mpr
    intro n hi hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,e⟩ := mem_image.mp hk
    exact ne (column_eq (a:=a) H e.symm)

theorem index (h a q : I → ℕ) (H : Private q) :
    (products (points a q (fun i => range (h i)))).card = distinct h a q := by
  apply congrArg Finset.card
  ext z
  simp only [products,mem_image,mem_powerset,mem_univ,true_and]
  constructor
  · rintro ⟨s,hs,rfl⟩
    let v := fun i => (range (h i)).filter fun j => q i * 3^(a i+j) ∈ s
    have he : points a q v = s := by
      ext x
      constructor
      · intro m
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp hj).2
      · intro m
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hs m)
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,m⟩,rfl⟩⟩
    refine ⟨fun i => ⟨v i,mem_powerset.mpr (filter_subset _ _)⟩,?_⟩
    exact (value_eq a q H v).symm.trans (congrArg (fun u => ∏ n ∈ u, n) he)
  · rintro ⟨v,rfl⟩
    refine ⟨points a q (fun i => (v i).val),?_,value_eq a q H _⟩
    intro x hx
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
    obtain ⟨j,mj,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_powerset.mp (v i).property mj,rfl⟩⟩

theorem closedSet (h a q : I → ℕ) (H : Private q) :
    6 * (products (points a q (fun i => range (h i)))).card =
      (∏ i, (h i+1)) * (6 + ∑ i, h i*(h i-1)) := by
  rw [index h a q H, closed h a q H]
#print axioms closedSet
end ActualSet

namespace ActualSet
open Finset Q3Column

theorem deletion {S T : Finset ℕ} (sub : S ⊆ T) :
    (products S).card ≤ (products T).card ∧
    (products T).card ≤ (products S).card * 2^(T.card-S.card) := by
  constructor
  · apply card_le_card
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨s,powerset_mono.mpr sub hs,rfl⟩
  · let f : ℕ × Finset ℕ → ℕ := fun p => p.1 * ∏ n ∈ p.2, n
    have inc : products T ⊆ ((products S) ×ˢ (T \ S).powerset).image f := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      have ht := mem_powerset.mp hs
      have u : (s ∩ S) ∪ (s \ S) = s := by ext; simp; tauto
      have d : Disjoint (s ∩ S) (s \ S) := by
        apply disjoint_left.mpr
        simp only [mem_inter,mem_sdiff]
        tauto
      refine mem_image.mpr ⟨(∏ n ∈ s ∩ S, n, s \ S),mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact mem_image.mpr ⟨s ∩ S,mem_powerset.mpr inter_subset_right,rfl⟩
      · exact mem_powerset.mpr (sdiff_subset_sdiff ht (Subset.refl _))
      · simpa only [f] using ((prod_union (f := fun x : ℕ => x) d).symm.trans
          (congrArg (fun w => ∏ n ∈ w, n) u))
    have b := (card_le_card inc).trans card_image_le
    rwa [card_product,card_powerset,card_sdiff_of_subset sub] at b

theorem bounds {I : Type} [Fintype I] [DecidableEq I] (h a q : I → ℕ)
    (H : Private q) {T : Finset ℕ}
    (sub : points a q (fun i => range (h i)) ⊆ T) :
    let cost := (∏ i, (h i+1)) * (6 + ∑ i, h i*(h i-1))
    let m := T.card - (points a q (fun i => range (h i))).card
    cost ≤ 6 * (products T).card ∧ 6 * (products T).card ≤ cost * 2^m := by
  dsimp only
  rw [← closedSet h a q H, mul_assoc 6 _ (2^_)]
  exact ⟨Nat.mul_le_mul_left _ (deletion sub).1,Nat.mul_le_mul_left _ (deletion sub).2⟩

#print axioms bounds
end ActualSet
