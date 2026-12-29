-- Lean 4.30.0-rc2. No preselected menu. Each failed row nominates its own adverse witness.
import StripLooseKey
namespace StripLooseAll
open GuardLinkScale GuardLinkLive GuardLinkBook GuardDualTable GuardDualSlope ForestGateFamily
open StripTriNetwork ForestLateTable StripLoose StripLooseKey Finset Classical
noncomputable section
variable {n m : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n}

def Universal (m : ℕ) (X : Data n) :=
  ∀ Y : Data n, Ok Y → Safe m X Y ∧ Safe m Y X
def leak (m : ℕ) (S : Finset ℕ) (F : ℕ → Data n) :=
  S.filter fun i => ¬Universal m (F i)

theorem witness {X : Data n} (b : ¬Universal m X) :
    ∃ (Y : Data n) (A : Anchor n), Ok Y ∧ out X A.r A.side=out Y A.s A.side ∧
      ¬(Safe m X Y ∧ Safe m Y X) := by
  obtain ⟨Y,p⟩ := not_forall.mp b
  obtain ⟨d,h⟩ := Classical.not_imp.mp p
  by_cases e : Safe m X Y
  · obtain ⟨A,f⟩ := not_forall.mp (show ¬Safe m Y X from fun l => h ⟨e,l⟩)
    exact ⟨Y,⟨A.s,A.r,A.side⟩,d,(Classical.not_imp.mp f).1.symm,h⟩
  obtain ⟨A,f⟩ := not_forall.mp e
  exact ⟨Y,A,d,(Classical.not_imp.mp f).1,h⟩

theorem charge (p : price n m≤height n/100) (f : Loose S F) (g : Loose U G)
    (sub : U⊆S) (b : ∀ i∈U, ¬(Safe m (F i) (G i) ∧ Safe m (G i) (F i))) :
    U.card≤2*size n m := by
  have w : U⊆erased m S U F G := by
    intro i v
    by_contra t
    exact b i v ⟨clean (sub v) v (fun h => t (mem_union_left _ (mem_image.mpr ⟨(i,i),h,rfl⟩))),
      clean v (sub v) (fun h => t (mem_union_right _ (mem_image.mpr ⟨(i,i),h,rfl⟩)))⟩
  rw [two_mul]
  exact (card_le_card w).trans ((card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans (StripLooseLive.total p f g)) (card_image_le.trans (StripLooseLive.total p g f))))

theorem loss (a : 2^128≤n) (p : price n m≤height n/100) (f : Loose S F) :
    (leak m S F).card≤2^amount n*(2*size n m) := by
  letI : Nonempty (Data n) := ⟨F 0⟩
  letI : Nonempty (Anchor n) := ⟨⟨0,0,false⟩⟩
  let V := leak m S F
  have pick (i) (u : i∈V) := witness (mem_filter.mp u).2
  choose! G A y using pick
  let T := fun q => V.filter (fun i => token (G i) (A i)=q)
  have small (q : Token n) : (T q).card≤2*size n m := by
    have v {i} (u : i∈T q) := (mem_filter.mp u).1
    have l : T q ⊆ S := (filter_subset ..).trans (filter_subset ..)
    exact charge p f (group a f l A (fun i u => (y i (v u)).1) (fun i u => (y i (v u)).2.1)
      (fun i u k w => (mem_filter.mp u).2.trans (mem_filter.mp w).2.symm)) l
      (fun i u => (y i (v u)).2.2)
  have sub : V⊆univ.biUnion T := fun i u => mem_biUnion.mpr
    ⟨_,mem_univ _,mem_filter.mpr ⟨u,rfl⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun q _ => small q)))
  rw [card_univ,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (sizeBound n))

theorem simultaneous (a : 2^128≤n) (p : price n m≤height n/100) (f : Kept S F) :
    ∃ W⊆S, S.card≤W.card+2^amount n*(2*size n m) ∧ ∀ i∈W, Universal m (F i) := by
  let V := leak m S F
  refine ⟨S \ V,sdiff_subset,?_,?_⟩
  · have := loss a p (ofOrdered f.1.1)
    rw [card_sdiff_of_subset (show V⊆S from filter_subset ..)]
    unfold V;omega
  intro i u
  obtain ⟨v,w⟩ := mem_sdiff.mp u
  exact of_not_not (fun t => w (mem_filter.mpr ⟨v,t⟩))

theorem half (a : 2^128≤n) (f : live S F) :
    ∃ W⊆S, S.card≤2*W.card ∧ ∀ i∈W, Universal (amount n+1) (F i) := by
  have p := allowed a (fits a)
  obtain ⟨W,u,h,b⟩ := simultaneous a p f.1.1
  have l : 2*(2^amount n*(2*size n (amount n+1))) ≤ S.card := by
    apply le_trans _ f.1.2.2
    rw [size,← pow_succ',← pow_add,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    unfold bits price at *;omega
  exact ⟨W,u,by omega,b⟩
#print axioms loss
#print axioms simultaneous
#print axioms half
end
end StripLooseAll
