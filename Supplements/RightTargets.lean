import StripProportion
namespace RightTargets
open StripProportion Clock24 CrossScale Finset Classical
def meet (N x : ℕ) (A : Finset ℕ) (D : Finset ℤ) : Prop :=
  ∃ z∈A, ∃ m≤N, ∃ t : ℕ, (t:ℤ)-m∈D ∧ run x m=run z t

theorem anchors {W B r : ℕ} {S A : Finset ℕ} {D : Finset ℤ} (l : 96≤W)
    (v : A.card*D.card≤2^(W/48)) (s : S⊆range (2^W)) (m : 2^W<S.card*(W+1)^2) :
    ((S.filter (fun t => meet (B+W+W) (r+2^B*t) A D)).card:ℝ) ≤ rate W * S.card := by
  let N := B+W+W
  let F : ℕ × ℤ → ℕ := fun p => run p.1 ((N:ℤ)+p.2).toNat
  let Y := (A ×ˢ D).image F
  have q : Y.card ≤ 2^(W/48) := by
    apply Finset.card_image_le.trans
    rwa [Finset.card_product]
  apply le_trans _ (selected (r:=r) (B:=B) l q s m)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i e
  obtain ⟨j,z,a,k,h,t,d,b⟩ := Finset.mem_filter.mp e
  refine Finset.mem_filter.mpr ⟨j,Finset.mem_image.mpr ⟨(z,(t:ℤ)-k),mem_product.mpr ⟨a,d⟩,?_⟩⟩
  change k ≤ N at h
  change run z ((N:ℤ)+((t:ℤ)-k)).toNat = run (r+2^B*i) N
  rw [show ((N:ℤ)+((t:ℤ)-k)).toNat=t+(N-k) by omega,shifted,←b,←shifted,Nat.add_sub_of_le h]
#print axioms anchors
end RightTargets
