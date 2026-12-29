-- Lean 4.30.0-rc2. Joint restriction on the actual cardinality and a chain of cold denominators.
import IslandPortRatioQuietRefine
namespace IslandPortRatioQuietChain
open GuardLinkJumpNetwork GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample
open StripPoolBlind IslandPortRatioPalette GuardLinkQuietDen GuardLinkQuietGrid GuardLinkQuietActive
open StripTriStamp Finset Classical IslandPortRatioQuietMod IslandPortRatioQuietTwo
open IslandPortRatioQuietRefine ForestGateFamily IslandPortRatioFineJoint
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {a K : ℕ} {i j : Arm n}
def branches (n : ℕ) (q : ℤ) := ((q-1)/(radix n:ℤ)+1).toNat
theorem chain (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (J : ℕ → Arm n) (q : ℕ → ℤ) (m : ℕ) (s : J 0=i)
    (w : ∀ t<m, 0<q t ∧ ¬Hot f r E A B (J (t+1)) ∧
      den (F f a) i (J (t+1))=den (F f a) i (J t)*q t) :
    ((A∪B).image (L f r a i (J m))).card ≤ ∏ t∈range m,branches n (q t) := by
  induction m with
  | zero =>
    rw [s,range_zero,prod_empty]
    apply card_le_one.mpr
    intro x X y Y
    obtain ⟨_,_,rfl⟩ := mem_image.mp X
    obtain ⟨_,_,rfl⟩ := mem_image.mp Y
    simp [L]
  | succ m ih =>
    obtain ⟨P,C,e⟩ := w m (Nat.lt_succ_self _)
    rw [prod_range_succ]
    exact (refineCount p g k M u v H h C P e).trans
      (Nat.mul_le_mul_right _ (ih fun t l => w t (Nat.lt_succ_of_lt l)))
theorem endCap (c : Complex f E W K) (g : ∀ z∈W, RowsAt f z E (r z))
    (M : a∈E) (p : real (F f a)) {S : Finset ℕ} (sub : S⊆W) (i j : Arm n) :
    S.card ≤ (S.image (L f r a i j)).card *
      (2^(height n-K)/((radix n:ℤ)*den (F f a) i j).toNat+1) := by
  let U := L f r a i j
  let D := (radix n:ℤ)*den (F f a) i j
  have d : 0<D := mul_pos (by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)) (positive ..)
  let T := fun x => S.filter fun y => U y=x
  have b : S ⊆ (S.image U).biUnion T := fun x X =>
    mem_biUnion.mpr ⟨U x,mem_image_of_mem _ X,mem_filter.mpr ⟨X,rfl⟩⟩
  apply (card_le_card b).trans
  apply card_biUnion_le.trans
  apply sum_le_card_nsmul
  intro x X
  obtain ⟨y,Y,rfl⟩ := mem_image.mp X
  apply ForestJumpFiber.cap _ (V f r a i) (V f r a i y) (D:=D.toNat) (by omega)
  · intro z Z
    rw [Int.toNat_of_nonneg d.le]
    exact necessary p (g z (sub (mem_filter.mp Z).1)) (g y (sub Y)) M (mem_filter.mp Z).2
  intro z Z t T ne
  have e := ForestJumpSize.bound c g M (sub (mem_filter.mp Z).1) (sub (mem_filter.mp T).1) ne i.1 i.2
  exact ⟨sub_ne_zero.mp e.1,by push_cast;exact e.2⟩
theorem budget (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (J : ℕ → Arm n) (q : ℕ → ℤ) (m : ℕ) (s : J 0=i)
    (w : ∀ t<m, 0<q t ∧ ¬Hot f r E A B (J (t+1)) ∧
      den (F f a) i (J (t+1))=den (F f a) i (J t)*q t)
    (c : Complex f E W K) :
    (A∪B).card ≤ (∏ t∈range m,branches n (q t)) *
      (2^(height n-K)/((radix n:ℤ)*den (F f a) i (J m)).toNat+1) :=
  (endCap c g M (p a M) (union_subset u v) i (J m)).trans
    (Nat.mul_le_mul_right _ (chain p g k M u v H h J q m s w))
#print axioms budget
end
end IslandPortRatioQuietChain
