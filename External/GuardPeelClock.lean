-- Lean 4.30.0-rc2. Disjoint time intervals up to the first large odd descent.
import GuardPeelSpread
namespace GuardPeelClock
open IslandPortRealMenu GuardPeelSpread GuardMissEnergy GuardMissPair Finset CrossScale Classical
noncomputable section
def path (L r x : ℕ) := ((range r).filter (Safe L x)).image (run x)
def apart (L r : ℕ) (T : Finset ℕ) :=
  ∀ x∈T, ∀ y∈T, x≠y → Disjoint (path L r x) (path L r y)
theorem many {F : Finset ℕ} {D r : ℕ} (d : 384≤D) (r0 : 0<r) (u : r*r≤M D)
    (a : 6*M D^5 < F.card) (n : ℕ) (l : n≤r) :
    ∃ T ⊆ F, T.card=n ∧ apart (M D) r T := by
  induction n with
  | zero => exact ⟨∅,by simp [apart]⟩
  | succ n ih =>
    obtain ⟨T,s,t,g⟩ := ih (by omega)
    let Z := T.biUnion (path (M D) r)
    have b : Z.card≤M D := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ r (fun x _ => card_image_le.trans
        ((card_filter_le ..).trans (card_range _).le))).trans
      rw [smul_eq_mul,t]
      exact (Nat.mul_le_mul_right _ (by omega : n≤r)).trans u
    obtain ⟨x,h,v⟩ := not_subset.mp (show ¬F⊆menu D Z from
      fun m => a.not_ge ((card_le_card m).trans (IslandPortFanUnion.menuBound d b)))
    have q : ∀ y∈T, Disjoint (path (M D) r x) (path (M D) r y) := by
      intro y f
      apply disjoint_left.mpr
      intro z p w
      obtain ⟨i,k,rfl⟩ := mem_image.mp p
      obtain ⟨i0,i1⟩ := mem_filter.mp k
      have e : r≤M D := (Nat.le_mul_of_pos_left r r0).trans u
      exact v (IslandPortRealMenu.mem ((mem_range.mp i0).trans_le e) i1
        (mem_biUnion.mpr ⟨y,f,w⟩))
    have z : x∉T := by
      intro m
      have p : run x 0∈path (M D) r x := mem_image.mpr
        ⟨0,mem_filter.mpr ⟨mem_range.mpr r0,by simp [Safe]⟩,rfl⟩
      exact disjoint_left.mp (q x m) p p
    refine ⟨insert x T,insert_subset h s,by rw [card_insert_of_notMem z,t],?_⟩
    intro i p j w e
    rcases mem_insert.mp p with rfl|hp <;> rcases mem_insert.mp w with rfl|w
    · contradiction
    · exact q j w
    · exact (q i hp).symm
    exact g i hp j w e

theorem levelsApart {P : Family} {V : ℕ → ℕ → Finset ℕ} {i x j H : ℕ}
    (t : j∈levels P V i x H) {D r : ℕ} (d : 384≤D) (r0 : 0<r) (u : r*r≤M D)
    (l : 2*D≤j-i) :
    ∃ T ⊆ states P V i x j, T.card=r ∧ apart (M D) r T := by
  apply many d r0 u _ r le_rfl
  apply lt_of_lt_of_le _ (show 2^((j-i)/96)≤_ from (mem_filter.mp t).2)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show 6<2^3 by decide)
    (by unfold M;positivity : 0<M D^5))
  unfold M
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem collision {T : Finset ℕ} {L r x y a b : ℕ} (p : apart L r T)
    (s : x∈T) (t : y∈T) (e : x≠y) (u : a<r) (v : b<r)
    (m : run x a=run y b) :
    (∃ i<a, run x i%2=1 ∧ L*(3*run x i+1)<x) ∨
    (∃ i<b, run y i%2=1 ∧ L*(3*run y i+1)<y) := by
  by_cases h : Safe L x a
  · right
    apply IslandPortFanDrop.witness
    intro w
    exact disjoint_left.mp (p x s y t e) (mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_range.mpr u,h⟩,m⟩) (mem_image.mpr
      ⟨b,mem_filter.mpr ⟨mem_range.mpr v,w⟩,rfl⟩)
  exact .inl (IslandPortFanDrop.witness h)
#print axioms levelsApart
#print axioms collision
end
end GuardPeelClock
