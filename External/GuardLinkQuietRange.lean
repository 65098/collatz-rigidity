-- Lean 4.30.0-rc2. Joint range of both images with no precision, clock proximity or cutoff hypothesis.
import GuardLinkQuietCold
namespace GuardLinkQuietRange
open GuardLinkQuietCold
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork
open GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkQuietOrder GuardLinkJumpChain GuardLinkJumpExtreme GuardLinkQuietSqueeze
open IslandPortRatioPalette IslandPortRatioPoolWord GuardLinkQuietDen GuardLinkQuietGrid
open GuardLinkQuietActive Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ} {a m X Y : ℕ}
    {i j : Arm n}
theorem narrow {U V : Finset ℕ} {P : ℕ → ℤ} {D : ℤ}
    (b : U.Nonempty) (c : V.Nonempty)
    (s : ∀ x∈U,∀ y∈V,P x<P y) (l : ∀ x∈U,∀ y∈V,|P x-P y|<D) :
    ∀ x∈U ∪ V,∀ y∈U ∪ V,|P x-P y|<D := by
  obtain ⟨x,X,g⟩ := exists_min_image U P b
  obtain ⟨y,Y,h⟩ := exists_max_image V P c
  have e (z) (Z : z∈U ∪ V) : P x≤P z ∧ P z≤P y := by
    rcases mem_union.mp Z with m|m
    · exact ⟨g z m,(s z m y Y).le⟩
    exact ⟨(s x X z m).le,h z m⟩
  intro i I j J
  have := e i I
  have := e j J
  have := abs_lt.mp (l x X y Y)
  rw [abs_lt];omega

theorem diameter (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B)
    (h : Hot f r E A B i) (t : ¬Hot f r E A B j) :
    let P := L f r a i j
    Disjoint (A.image P) (B.image P) ∧
    ∀ x∈A ∪ B,∀ y∈A ∪ B,|P x-P y|<den (F f a) i j := by
  intro P
  have key0 (x) (X : x∈A) (y) (Y : y∈B) := cold p (g _ (u X)) (g _ (v Y)) k M
    (every p g u v H X Y h) (show ¬active f r E j x y from fun e => t ⟨x,X,y,Y,e⟩)
  have l (x) (X : x∈A) (y) (Y : y∈B) := small p (g _ (u X)) (g _ (v Y)) k M
    (every p g u v H X Y h) j
  constructor
  · rw [disjoint_left]
    intro z Z T
    obtain ⟨x,X,rfl⟩ := mem_image.mp Z
    obtain ⟨y,Y,e⟩ := mem_image.mp T
    rcases key0 x X y Y with b|b
    · exact b.2.ne e
    exact b.2.ne' e
  obtain ⟨x,X,y,Y,_⟩ := h
  by_cases w : less f r a j x y
  · rw [union_comm]
    apply narrow ⟨y,Y⟩ ⟨x,X⟩
    · intro z Z q Q
      exact ((key0 q Q z Z).resolve_right (fun m => m.1 ((H a M j x X y Y q Q z Z).mp w))).2
    intro z Z q Q
    rw [abs_sub_comm]; exact l q Q z Z
  apply narrow ⟨x,X⟩ ⟨y,Y⟩ _ l
  intro z Z q Q
  exact ((key0 z Z q Q).resolve_left (fun m => w ((H a M j x X y Y z Z q Q).mpr m.1))).2
theorem count (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B)
    (h : Hot f r E A B i) (t : ¬Hot f r E A B j) :
    let P := L f r a i j
    (((A.image P).card+(B.image P).card-1:ℕ):ℤ)*radix n < den (F f a) i j := by
  intro P
  obtain ⟨d,b⟩ := diameter p g k M u v H h t
  let S := (A ∪ B).image P
  have l : S.card=(A.image P).card+(B.image P).card := by
    unfold S;rw [image_union,card_union_of_disjoint d]
  obtain ⟨x,X,_,_,_⟩ := h
  obtain ⟨m,G,z⟩ := exists_min_image S id ⟨P x,mem_image.mpr ⟨x,mem_union_left _ X,rfl⟩⟩
  obtain ⟨q,Q,y⟩ := exists_max_image S id ⟨m,G⟩
  have J : (S.card-1:ℕ) ≤ (q-m).toNat/radix n := by
    let T := fun c : ℤ => ((c-m)/radix n).toNat
    have pos : (0:ℤ)<radix n := by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)
    have eq (c) (C : c∈S) : (T c:ℤ)*radix n=c-m := by
      have e : m≤c := z c C
      unfold T
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr e) pos.le)]
      apply Int.ediv_mul_cancel
      obtain ⟨i,I,rfl⟩ := mem_image.mp C
      obtain ⟨j,J,rfl⟩ := mem_image.mp G
      exact GuardLinkQuietDen.dvd (p a M) (g i (union_subset u v I)) (g j (union_subset u v J)) M
    have size : S.card≤(range ((q-m).toNat/radix n+1)).card := by
      apply card_le_card_of_injOn T
      · intro c C
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        apply (Nat.le_div_iff_mul_le (show 0<radix n from Nat.two_pow_pos _)).mpr
        zify
        rw [eq c C]
        have : c≤q := y c C
        omega
      intro c C d D w
      have e := eq c C
      rw [w,eq d D] at e
      omega
    rw [card_range] at size
    exact Nat.sub_le_iff_le_add.mpr size
  have K := (Nat.le_div_iff_mul_le (show 0<radix n from Nat.two_pow_pos _)).mp J
  rw [←l]
  zify at K
  have mq : m≤q := z q Q
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr mq)] at K
  have pos := positive (F f a) i j
  obtain ⟨i,I,rfl⟩ := mem_image.mp Q
  obtain ⟨j,J0,rfl⟩ := mem_image.mp G
  have B := b i I j J0
  unfold P at *
  exact K.trans_lt ((le_abs_self _).trans_lt B)
#print axioms count
end
end GuardLinkQuietRange
