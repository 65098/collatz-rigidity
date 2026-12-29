-- Lean 4.30.0-rc2. Every strict rank comparison uses the same scalar order on words.
import GuardLinkJumpCuts
import GuardLinkJumpNetwork
namespace GuardLinkJumpRank
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpCuts GuardLinkJumpExtreme
open GuardLinkPoolOrder
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ} {C : Finset (Col n)}
    {x y z m q : ℕ} {s t : ℕ → ℕ → ℕ}
def shift (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (m q x : ℕ) :=
  (baseX (F f q) (r x q):ℤ)-baseX (F f m) (r x m)
def level (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (s : ℕ → ℕ → ℕ) (C : Finset (Col n))
    (m x y : ℕ) := GuardLinkJumpCuts.rank f r x y (s x y) m C
def OrderData (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ)
    (C : Finset (Col n)) (s t : ℕ → ℕ → ℕ) :=
  ∀ x∈W,∀ y∈W,s x y∈E ∧ t x y∈E ∧
    (∀ i∈E,gapAt f r x y (s x y)≤gapAt f r x y i ∧ gapAt f r x y i≤gapAt f r x y (t x y)) ∧
    ∀ i∈E,∀ q∈E,∀ b : Bool,∀ j∈C,jumps f r x y i q j b →
      ∀ l∈C,(jumps f r x y i q l b ↔ jumps f r x y (s x y) (t x y) l b)
theorem strict (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (g : ∀ z∈W, RowsAt f z E (r z)) (a : OrderData f r E W C s t)
    (M : m∈E) (Q : q∈E) (X : x∈W) (Y : y∈W) :
    level f r s C m x y < level f r s C q x y ↔
      shift f r m q y < shift f r m q x ∧ ∃ j∈C,∃ b,jumps f r x y m q j b := by
  obtain ⟨S,_,u,e⟩ := a x X y Y
  have z : gapAt f r x y q-gapAt f r x y m = shift f r m q x-shift f r m q y := by
    unfold gapAt diff shift;ring
  unfold level
  constructor
  · intro h
    have w : gapAt f r x y m < gapAt f r x y q := by
      by_contra! H
      exact h.not_ge (cuts p k (g x X) (g y Y) S u e Q M H).1
    refine ⟨by omega,?_⟩
    by_contra! ne
    exact h.ne ((cuts p k (g x X) (g y Y) S u e M Q w.le).2.2.mpr ne)
  rintro ⟨h,j,J,b,B⟩
  have v := cuts p k (g x X) (g y Y) S u e M Q (by omega)
  exact lt_of_le_of_ne v.1 (fun eq => v.2.2.mp eq j J b B)

theorem transitive (p : ∀ i∈E, real (F f i))
    (g : ∀ z∈W, RowsAt f z E (r z)) (M : m∈E) (Q : q∈E)
    (X : x∈W) (Y : y∈W) (Z : z∈W) {j : Col n} {b : Bool}
    (d : shift f r m q y < shift f r m q x) (h : shift f r m q z < shift f r m q y)
    (k : ∀ i∈E,∀ l∈E,key (F f i)=key (F f l))
    (B : jumps f r x y m q j b) (D : jumps f r y z m q j b) :
    jumps f r x z m q j b := by
  let V := fun i x => rem0 (F f i) j b (r x i)
  have test {u v} (U : u∈W) (L : v∈W) (w : shift f r m q v < shift f r m q u) :
      jumps f r u v m q j b ↔ V m u<V m v ∧ V q v≤V q u := by
    let S := fun i => slot (F f i) (r u i) (r v i) j b
    have eq : S m=S q := GuardLinkJumpChain.pinned (k m M q Q)
      ((g u U).2 m M q Q j b) ((g v L).2 m M q Q j b)
    have a0 : gapAt f r u v m≤gapAt f r u v q := by unfold gapAt diff;unfold shift at w;omega
    have R : GuardLinkJumpChain.proj (S m) (gapAt f r u v m)≤
        GuardLinkJumpChain.proj (S q) (gapAt f r u v q) := by
      rw [eq];exact GuardLinkJumpChain.mono _ a0
    change disp _ j b (r u m) (r v m)/(GuardLinkPoolPhase.m (F f m) j b:ℤ) ≤
      disp _ j b (r u q) (r v q)/(GuardLinkPoolPhase.m (F f q) j b:ℤ) at R
    unfold jumps changeAt
    have H : value (F f m) j b (r u m)=value (F f q) j b (r u q) := (g u U).2 m M q Q j b
    have G : value (F f m) j b (r v m)=value (F f q) j b (r v q) := (g v L).2 m M q Q j b
    rw [rounded (p m M) ((g u U).1 m M).1 ((g v L).1 m M).1,
        rounded (p q Q) ((g u U).1 q Q).1 ((g v L).1 q Q).1,H,G] at R ⊢
    simp only [GuardLinkPoolOrder.order,decide_eq_true_eq,V] at R ⊢
    split_ifs at R ⊢ <;> omega
  have L := (test X Y d).mp B
  have R := (test Y Z h).mp D
  exact (test X Z (h.trans d)).mpr ⟨L.1.trans R.1,R.2.trans L.2⟩
#print axioms strict
#print axioms transitive
end
end GuardLinkJumpRank
