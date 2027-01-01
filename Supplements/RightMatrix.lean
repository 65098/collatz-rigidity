import StripBucketJoint
namespace RightMatrix
open GuardDualTable GuardDualSync StripBucketJoint StripGateBuckets Finset Classical Filter

theorem extrema {n : ℕ} {D : Data n} (p : Ok D) :
    ∃ j k, (∀ i, D.h k ≤ D.h i ∧ D.h i ≤ D.h j) ∧ n≤ D.h j-D.h k := by
  obtain ⟨j,_,x⟩ := exists_max_image univ D.h univ_nonempty
  obtain ⟨k,_,y⟩ := exists_min_image univ D.h univ_nonempty
  have e : (univ.image D.h) ⊆ Icc (D.h k) (D.h j) := by
    intro h w
    obtain ⟨i,v,rfl⟩ := mem_image.mp w
    exact mem_Icc.mpr ⟨y i v,x i v⟩
  have v := card_le_card e
  rw [card_image_of_injective _ p.1,card_univ,Fintype.card_fin,Nat.card_Icc] at v
  exact ⟨j,k,fun i => ⟨y i (mem_univ _),x i (mem_univ _)⟩,by omega⟩

theorem common :
    ∀ᶠ n in atTop, ∀ {S : Finset ℕ} {D : ℕ → Data n}, Matrix S D →
      (∀ i∈S, Safe (D i)) → ∃ j k, ∀ i∈S,
        n ≤ (D i).h j-(D i).h k ∧
        ((D i).z j,(D i).v k) ∈ self (D i) j k ∧
        StripGateCore.stable (2^((D i).h j-(D i).h k-n/2)) (self (D i) j k) := by
  filter_upwards [StripGateBuckets.lower,eventually_ge_atTop 5000] with n b a
  intro S D m f
  by_cases q : S.Nonempty
  · obtain ⟨u,w⟩ := q
    obtain ⟨j,k,_,g⟩ := extrema (m.1 u w)
    refine ⟨j,k,?_⟩
    intro i e
    have l : n ≤ (D i).h j-(D i).h k := by
      rw [(m.2.1 i e u w j).1,(m.2.1 i e u w k).1]
      exact g
    have r := m.1 i e
    have t := neighbors (j:=j) (k:=k) a r (f i e) (by omega)
    have c := b _ (r.2 j).1 _ l
    refine ⟨l,t.1,?_⟩
    intro y z
    exact ⟨c.trans_lt (t.2.1 y z).1,c.trans_lt (t.2.1 y z).2⟩
  exact ⟨0,0,fun i e => (q ⟨i,e⟩).elim⟩
#print axioms extrema
#print axioms common
end RightMatrix
