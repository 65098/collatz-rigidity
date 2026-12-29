-- Lean 4.30.0-rc2. Uniform control against any prescribed family of live tables.
import GuardLinkLive
import StripTriNetwork
namespace GuardLinkBook
open GuardLinkScale GuardLinkLive GuardDualTable GuardDualSlope GuardDualFuture
open ForestGateFamily StripTriNetwork ForestLateTable ForestLateScale IslandPortDigitAfter
open Finset Classical Filter
noncomputable section
variable {n m : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n}
def Safe (m : ℕ) (X Y : Data n) := ∀ A : Anchor n,
    out X A.r A.side=out Y A.s A.side → Good m A X Y
theorem clean {i k} (u : i∈S) (v : k∈U) (h : (i,k)∉allBad m S U F G) :
    Safe m (F i) (G k) := by
  rintro ⟨r,s,t⟩ e
  by_contra q
  exact h (mem_biUnion.mpr ⟨(t,r,s),mem_univ _,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨u,v⟩,e⟩,q⟩⟩)
def erased (m : ℕ) (S U : Finset ℕ) (F G : ℕ → Data n) :=
  (allBad m S U F G).image Prod.fst ∪ (allBad m U S G F).image Prod.snd
theorem small (p : price n m≤height n/100) (f : Kept S F) (g : Kept U G) :
    (erased m S U F G).card ≤ 2*size n m := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (total p f g))
    (card_image_le.trans (total p g f)))
theorem allowed (a : 2^128≤n) (l : m≤height n/200) : price n (m+1)≤height n/100 := by
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have h : 5*(6*(n+2)+3)+15≤height n/200 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<200),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have y : 100≤n := by omega
    clear a c l
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le y
    ring_nf;omega
  unfold price;omega
theorem family {ι : Type} (a : 2^128≤n) (l : m≤height n/200)
    (f : live S F) (I : Finset ι) (b : I.card≤2^m)
    (U : ι → Finset ℕ) (G : ι → ℕ → Data n) (g : ∀ i∈I, Kept (U i) (G i)) :
    ∃ W⊆S, S.card≤2*W.card ∧ ∀ i∈W,∀ q∈I,∀ k∈U q,
      Safe (m+1) (F i) (G q k) ∧ Safe (m+1) (G q k) (F i) := by
  let V := fun q => erased (m+1) S (U q) F (G q)
  let B := I.biUnion V
  refine ⟨S \ B,sdiff_subset,?_,?_⟩
  · have p := allowed a l
    have u : B.card≤2^m*(2*size n (m+1)) := by
      apply card_biUnion_le.trans
      apply le_trans _ (Nat.mul_le_mul_right _ b)
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (fun q h => small p f.1.1 (g q h))
    have h : 2*B.card≤S.card := by
      apply (Nat.mul_le_mul_left 2 u).trans
      apply le_trans _ f.1.2.2
      rw [size,← pow_succ',← pow_add,← pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      unfold bits price at *;omega
    have := card_le_card (show S⊆(S \ B)∪B from fun i v => by
      by_cases w : i∈B
      · exact mem_union_right _ w
      exact mem_union_left _ (mem_sdiff.mpr ⟨v,w⟩))
    have := card_union_le (S \ B) B
    omega
  intro i v q h k w
  obtain ⟨x,y⟩ := mem_sdiff.mp v
  have r : i∉V q := fun c => y (mem_biUnion.mpr ⟨q,h,c⟩)
  exact ⟨clean x w (fun e => r (mem_union_left _ (mem_image.mpr ⟨(i,k),e,rfl⟩))),
    clean w x (fun e => r (mem_union_right _ (mem_image.mpr ⟨(k,i),e,rfl⟩)))⟩
theorem original {X Y : Data n} (s : Safe m X Y) {A : Anchor n}
    (e : out X A.r A.side=out Y A.s A.side) {j k : Col n}
    (h : Offset A j k (14+price n m) X Y) {t} (l : t≤last n) :
    ¬Near (2^cut n t) (2^t) (X.z j) (Y.v k) := by
  have p := s A e t l j k (by unfold Offset at *;omega)
  have g : saving m A X Y j k=price n m := by unfold saving Offset at *;omega
  simpa [g] using p
#print axioms family
#print axioms original
end
end GuardLinkBook
