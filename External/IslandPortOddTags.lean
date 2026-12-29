-- Lean 4.30.0-rc2. The first offending odd state belongs to the separated prefix.
import IslandPortPostFork
namespace IslandPortOddTags
open IslandPortPostFork IslandPortRealMenu GuardPeelClock CrossScale Clock24 Finset Classical
noncomputable section
abbrev Idx := ℕ × ℕ
def Tag (L r x t : ℕ) := t<r ∧ Safe L x t ∧ run x t%2=1 ∧ L*(3*run x t+1)<x
theorem first {L r x : ℕ} (p : ¬Safe L x r) : ∃ t, Tag L r x t := by
  have e := IslandPortFanDrop.witness p
  obtain ⟨a,b,c⟩ := Nat.find_spec e
  refine ⟨Nat.find e,a,?_,b,c⟩
  intro i h u
  exact le_of_not_gt fun v => h.not_ge (Nat.find_min' e ⟨h.trans a,u,v⟩)
theorem next {L r x y t u : ℕ} (p : Tag L r x t) (q : Tag L r y u)
    (d : Disjoint (path L r x) (path L r y)) : T (run x t)≠T (run y u) := by
  intro h
  have b := p.2.2.1
  have c := q.2.2.1
  have a : run x t=run y u := by unfold T at h;split at h <;> split at h <;> omega
  exact disjoint_left.mp d (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr p.1,p.2.1⟩,a⟩)
    (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr q.1,q.2.1⟩,rfl⟩)
theorem grow (n : ℕ) : 2*fee n≤fee (n+2) := by
  unfold fee
  rw [← mul_assoc,mul_comm 2 8,mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
theorem fees (n : ℕ) : (∑ t∈range n, fee t)≤2*fee n+2*fee (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have : 2*fee n≤fee (n+1+1) := grow n
    omega

theorem shared {I : Finset Idx} {f t : Idx → ℕ} {L r : ℕ}
    (p : ∀ i∈I, Tag L r (f i) (t i))
    (d : ∀ i∈I, ∀ j∈I, i≠j → Disjoint (path L r (f i)) (path L r (f j)))
    (Z : Finset ℕ) (n : ℕ) :
    (I.filter fun i => ∃ u<n, run (f i) (t i+1+u)∈Z).card ≤
      Z.card*(2*fee n+2*fee (n+1)) := by
  let A := fun i => T (run (f i) (t i))
  let U := fun u => I.filter fun i => run (A i) u ∈ Z
  have inj : Set.InjOn A (I : Set Idx) := by
    intro i a j b e
    exact of_not_not fun ne => next (p i a) (p j b) (d i a j b ne) e
  have sub : (I.filter fun i => ∃ u<n, run (f i) (t i+1+u)∈Z) ⊆ (range n).biUnion U := by
    intro i h
    obtain ⟨a,u,b,v⟩ := mem_filter.mp h
    rw [shifted,run] at v
    exact mem_biUnion.mpr ⟨u,mem_range.mpr b,mem_filter.mpr ⟨a,v⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_left Z.card (fees n))
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  have one : ∀ y, ((I.image A).filter fun x => id x=y).card≤1 := by
    intro y
    exact card_le_one.mpr fun _ h _ g => (mem_filter.mp h).2.trans (mem_filter.mp g).2.symm
  have v : (U u).image A ⊆ (I.image A).filter fun x => run x u∈Z := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,a,rfl⟩,b⟩
  rw [← card_image_iff.mpr (inj.mono (show (U u : Set Idx) ⊆ I from fun _ m => (mem_filter.mp m).1))]
  exact (card_le_card v).trans ((StripInverse.capacity one u Z).trans_eq (by rw [one_mul];rfl))
#print axioms first
#print axioms next
#print axioms shared
end
end IslandPortOddTags
