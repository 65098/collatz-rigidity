-- Lean 4.30.0-rc2. Preserve the actual prefix witnesses until extraction.
-- Uses the selection argument of ForestDualPacking.chooseOne and the
-- right-list and synchronization interfaces of ForestDualTriple / ForestCoreSync.
import StripBucketWide
namespace StripBucketMatrix
open StripBucketWide ForestDualGate IslandPortGateDest IslandPortGateNormal
open StripGatePixel ForestGateFamily ForestGateUniversal ForestDualRight
open GateTest FloorVisits CrossScale Clock24 Filter Finset Classical
open GuardDualTable GuardDualSync ForestDualTriple
noncomputable section
variable {n : ℕ}
def Clean (D : Data n) := ∀ j, X D j∉StripBucketClean.banned (D.h j)
def Row (n : ℕ) (T E V : Finset ℕ) :=
  ∃ D : Data n, Ok D ∧ Clean D ∧ ∀ j, D.z j∈T ∧ first D j∈E ∧ D.v j∈V
theorem chooseOne (a : 2^128≤n) {Z F W : Finset ℕ} (p : Free n Z (F ∪ block n W)) :
    ∃ T E V : Finset ℕ, T.card=n+1 ∧ E.card=n+1 ∧ V.card≤n+1 ∧
      Disjoint (T.image (dest n)) Z ∧ Disjoint E F ∧ Disjoint V W ∧ Row n T E V := by
  have a0 : 20≤n := by omega
  obtain ⟨y,J,c,f⟩ := p
  obtain ⟨I,u,l⟩ := le_card_iff_exists_subset_card.mp (show n+1≤J.card from c)
  have g (j) (v : j∈I) := f j (u v)
  have r (j) (v : j∈I) := ForestGatePaths.single a0 (g j v).1.1 (g j v).1.2 (g j v).2.1
  choose! m z h using r
  have w (j) (v : j∈I) := (g j v).2.2.2.2.2 (m j) (z j) (h j v).1
  have e (j) (v : j∈I) (k) (t : k∈I) (o : k<j) :=
    ForestGatePaths.apart a0 (g k t).1.1 (g j v).1.2 o (g j v).2.1 (g k t).2.1 (h j v).1 (h k t).1
  have ne (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : z j≠z k := by
    rw [← (h j v).1.1,← (h k t).1.1]
    exact e j v k t o _ (Nat.le_add_right ..) _ (Nat.le_add_right ..)
  have ik : Set.InjOn z (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (ne k t j v b q.symm).elim
    · exact b
    exact (ne j v k t b q).elim
  let R := ForestDualPacking.tags n y m z
  have diff (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : R j≠R k := by
    intro q
    have b : prefixAt y j%2^(k+1) = prefixAt y k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤j+1))
    have t1 := params a (g j v).1
    apply StripGateRepeat.distinct (y:=prefixAt y j) (p:=R j) o
      (Finset.mem_sdiff.mp (g j v).2.1).1 (by rw [b];exact (Finset.mem_sdiff.mp (g k t).2.1).1)
      (g j v).2.2.1 t1.1 (params a (g k t).1).1 ((show j/40≤j/20 by omega).trans (IslandPortGateLists.scale a (g j v).1).1)
    · exact ⟨z j,m j,(h j v).1,mem_singleton_self _⟩
    rw [b,q]
    exact ⟨z k,m k,(h k t).1,mem_singleton_self _⟩
  have ir : Set.InjOn R (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (diff k t j v b q.symm).elim
    · exact b
    exact (diff j v k t b q).elim

  have other (j) (v : j∈I) : ∃ b t, Landing (2^height n) (prefixAt y j+1) b t ∧ t≤6*j ∧
      ¬Converges b ∧ Converges (z j) ∧ linked n (R j) b := by
    have H := (g j v).2.2.2.1
    obtain ⟨r,d⟩ := ForestDualLock.right a (g j v).1 H (h j v).1
    have S := d
    obtain ⟨_,t,_,b,_,q,_,s,_,e,_⟩ := d
    have conv := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp H).1)).2.2.1
    refine ⟨b,t,q,s,e,?_,j,_,r,(g j v).1,H,S,t,q,s,e⟩
    rw [← (h j v).1.1]
    exact (WordCover.reach _ _).mp conv
  choose! b t B using other
  let P := I.orderEmbOfFin l
  let D : Data n := ⟨y,P,m ∘ P,t ∘ P,z ∘ P,b ∘ P⟩
  have L (j) : P j∈I := I.orderEmbOfFin_mem l j
  refine ⟨I.image z,I.image R,I.image b,(card_image_of_injOn ik).trans l,
    (card_image_of_injOn ir).trans l,card_image_le.trans l.le,?_,?_,?_,
    D,⟨P.injective,?_⟩,fun j => (g _ (L j)).2.2.2.2.1,
    fun j => ⟨mem_image_of_mem z (L j),mem_image_of_mem R (L j),mem_image_of_mem b (L j)⟩⟩
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    obtain ⟨j,mj,rfl⟩ := mem_image.mp v
    exact (w j mj).1.2
  · apply disjoint_left.mpr
    intro x s u
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2 (mem_union_left _ u)
  · apply disjoint_left.mpr
    intro x s u
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2 (mem_union_right _ (ForestDualRight.locate a (B j v).2.2.2.2 u))
  intro j
  have v := L j
  obtain ⟨i,r,e,c,_⟩ := B _ v
  exact ⟨(g _ v).1,(g _ v).2.2.2.1,(h _ v).1,i,(h _ v).2.2,r,c,e⟩

theorem table (a : 2^128≤n)
    (p : ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free n Z F) :
    ∃ D : ℕ → Data n, (∀ i<groups n, Ok (D i) ∧ Clean (D i)) ∧
      ∀ i<groups n,∀ j<groups n,i≠j → apart (D i) (D j) := by
  have one (Z F W : Finset ℕ) (d : Z.card≤groups n*(n+1)) (f : F.card≤groups n*(n+1))
      (w : W.card≤groups n*(n+1)) :=
    chooseOne (W:=W) (F:=F) a (p Z (F ∪ block n W)
      (d.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))) (ForestDualTriple.budget f w))
  obtain ⟨f,g,k,h,b⟩ := ForestDualSelect3.select n _ (dest n) (Row n) one
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  choose! D R using fun i v => (h i v).2.2.2
  refine ⟨D,fun i v => ⟨(R i v).1,(R i v).2.1⟩,?_⟩
  intro i u j v r l m
  obtain ⟨A,B,C⟩ := b i u j v r
  obtain ⟨x,y,z⟩ := (R i u).2.2 l
  obtain ⟨X,Y,Z⟩ := (R j v).2.2 m
  exact ⟨fun e => disjoint_left.mp A (mem_image_of_mem _ x) (e.symm ▸ mem_image_of_mem _ X),
    fun e => disjoint_left.mp B y (e.symm ▸ Y),fun e => disjoint_left.mp C z (e.symm ▸ Z)⟩

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧
      (∀ i∈S, Clean (D i)) ∧ 2^bits n < (S.card+1)*2^fee n := by
  apply ((StripBucketWide.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨g,a⟩
  obtain ⟨D,h,q⟩ := table a g
  obtain ⟨S,u,m,l⟩ := ForestCoreSync.extract D (fun i v => (h i v).1) q
  exact ⟨S,D,m,fun i v => (h i (mem_range.mp (u v))).2,GuardDualSync.budget a l⟩
#print axioms chooseOne
#print axioms table
#print axioms forced
end
end StripBucketMatrix
