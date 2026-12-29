import ScaleAtom
namespace ScaleCover
open Finset Classical CrossScale NetGraph NetBad NetFinite NetSum NetCharge ScaleAtom Filter Topology
noncomputable section
variable {M L k : ℕ} {A : Finset ℕ}

theorem cover (u : legal (2*M) A) (L : ℕ) :
    ∃ B, legal (2*M) B ∧ B ⊆ A ∧ (∀ x ∈ A, x < L → x ∈ B) ∧
      (ScaleAtom.top M B).card ≤ L*peak M := by
  let S := A ∩ range L
  have f : ∀ x ∈ S, ∃ C, atom (2*M) C ∧ x ∈ C ∧ C ⊆ A :=
    fun _ a => existsAt u (mem_inter.mp a).1
  choose! C g using f
  let B := S.biUnion C
  have v : B ⊆ A := by
    intro y a
    obtain ⟨x,b,c⟩ := mem_biUnion.mp a
    exact (g x b).2.2 c
  have a : legal (2*M) B := by
    refine ⟨v.trans u.1,fun t => u.2.1 (v t),fun t => u.2.2.1 (v t),?_⟩
    intro y l r
    simp only [B,mem_biUnion]
    exact exists_congr fun x => and_congr_right fun t => (g x t).1.1.2.2.2 y l r
  refine ⟨B,a,v,fun x b c => ?_,?_⟩
  · have j : x ∈ S := mem_inter.mpr ⟨b,mem_range.mpr c⟩
    exact mem_biUnion.mpr ⟨x,j,(g x j).2.1⟩
  have z : ScaleAtom.top M B ⊆ S.biUnion (fun x => ScaleAtom.top M (C x)) := by
    intro y t
    obtain ⟨j,l⟩ := mem_inter.mp t
    obtain ⟨x,b,r⟩ := mem_biUnion.mp j
    exact mem_biUnion.mpr ⟨x,b,mem_inter.mpr ⟨r,l⟩⟩
  have o : S.card ≤ L := (card_le_card (show S ⊆ range L from inter_subset_right)).trans (card_range _).le
  apply ((card_le_card z).trans card_biUnion_le).trans
  apply (sum_le_card_nsmul S _ (peak M) (fun x t => ScaleAtom.bound (g x t).1)).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ o

theorem residual (p : 1≤k) (u : ∀ x ∈ A, E x)
    (w : ∀ x, E x → x < threshold k → x ∈ A) :
    F ≤ value A + StreamCost.tail k := by
  have a := NetSum.small (P:=fun x => E x ∧ x ∉ A) p
    (fun x h => le_of_not_gt (fun l => h.2 (w x h.1 l)))
  have e : part E = fun x => part (fun y => y ∈ A) x + part (fun y => E y ∧ y ∉ A) x := by
    funext x
    by_cases h : x ∈ A
    · simp [part,h,u x h]
    simp [part,h]
  rw [F,net,e,(paid _).tsum_add (paid _)]
  apply add_le_add _ a
  rw [tsum_eq_sum (s:=A) (fun x v => by simp [part,v])]
  exact le_of_eq (sum_congr rfl fun x v => by simp [part,v])

theorem captured (p : 1 ≤ k) (w : threshold k ≤ 2*M) :
    ∃ B, legal (2*M) B ∧ (ScaleAtom.top M B).card ≤ threshold k*peak M ∧
      F ≤ value B + StreamCost.tail k := by
  obtain ⟨B,b,v,h,l⟩ := cover (realSet (2*M)) (threshold k)
  exact ⟨B,b,l,residual p (fun x y => (mem_filter.mp (v y)).2)
    (fun x e z => h _ (mem_filter.mpr ⟨mem_range.mpr (z.trans_le w),e⟩) z)⟩
#print axioms captured
end
end ScaleCover
