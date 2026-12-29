-- Lean 4.30.0-rc2. Nested signatures on every homogeneous rectangle.
import GuardLinkQuietOrder
namespace GuardLinkQuietGrid
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a m q : ℕ} {i j : Arm n}
def Grid (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E A B : Finset ℕ) :=
  ∀ m∈E,∀ i : Arm n,∀ x∈A,∀ y∈B,∀ u∈A,∀ v∈B,
    (less f r m i x y ↔ less f r m i u v)
def profile (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E : Finset ℕ) (x y : ℕ) (i : Arm n) :=
  E.filter (fun m => less f r m i x y)
theorem split (p : ∀ m∈E,real (F f m)) (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y))
    (M : m∈E) (Q : q∈E) (h : less f r m i x y) (l : ¬less f r q i x y) :
    gapAt f r x y m < gapAt f r x y q := by
  let S := fun a => slot (F f a) (r x a) (r y a) i.1 i.2
  have eq : S m=S q := pinned (k m M q Q) (X.2 m M q Q i.1 i.2) (Y.2 m M q Q i.1 i.2)
  have h0 := (sign (i:=i) (p m M) M X Y).mp h
  have l0 := le_of_not_gt (mt (sign (i:=i) (p q Q) Q X Y).mpr l)
  change (S m).A*gapAt f r x y m < (S m).M*(S m).Y at h0
  rw [eq] at h0
  exact lt_of_mul_lt_mul_left (h0.trans_le l0) (S q).ha.le
theorem nested (p : ∀ m∈E,real (F f m)) (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y))
    (h : (profile f r E x y i).card ≤ (profile f r E x y j).card) :
    profile f r E x y i ⊆ profile f r E x y j := by
  by_contra w
  obtain ⟨m,M,L⟩ := not_subset.mp w
  have sub : profile f r E x y j ⊆ profile f r E x y i := by
    intro q Q
    obtain ⟨a,b⟩ := mem_filter.mp M
    obtain ⟨c,d⟩ := mem_filter.mp Q
    refine mem_filter.mpr ⟨c,?_⟩
    by_contra t
    exact (split p k X Y a c b t).not_ge
      (split p k X Y c a d (fun e => L (mem_filter.mpr ⟨a,e⟩))).le
  exact w (eq_of_subset_of_card_le sub h).symm.subset

theorem allPairs (p : ∀ m∈E,real (F f m)) (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (g : ∀ z∈W, RowsAt f z E (r z)) (u : A⊆W) (v : B⊆W)
    (H : Grid f r E A B) (X : x∈A) (Y : y∈B)
    (M : m∈profile f r E x y i) (Q : q∈E) (L : q∉profile f r E x y i) :
    ∀ z∈A,∀ t∈B,gapAt f r z t m < gapAt f r z t q := by
  intro z Z t T
  obtain ⟨a,b⟩ := mem_filter.mp M
  exact split p k (g z (u Z)) (g t (v T)) a Q ((H m a i x X y Y z Z t T).mp b)
    (fun l => L (mem_filter.mpr ⟨Q,(H q Q i x X y Y z Z t T).mpr l⟩))
#print axioms nested
#print axioms allPairs
end
end GuardLinkQuietGrid
