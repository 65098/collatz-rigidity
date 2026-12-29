-- Lean 4.30.0-rc2. Unrestricted disjoint initial paths of length proportional to each level gap.
import ForestForkPaths
import StripInverse
namespace IslandPortPostFork
open CrossScale Clock24 Finset Classical
noncomputable section

def trace (n x : ℕ) := (range n).image (run x)
def fee (n : ℕ) := 8*2^((17*n+23)/24)
theorem price (F Z : Finset ℕ) (n : ℕ) :
    (F.filter fun x => ¬Disjoint (trace n x) Z).card ≤ n*(Z.card*fee n) := by
  let U := fun t => F.filter fun x => run x t ∈ Z
  have sub : (F.filter fun x => ¬Disjoint (trace n x) Z) ⊆ (range n).biUnion U := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨v,l,g⟩ := not_disjoint_iff.mp b
    obtain ⟨t,h,rfl⟩ := mem_image.mp l
    exact mem_biUnion.mpr ⟨t,h,mem_filter.mpr ⟨a,g⟩⟩
  have one : ∀ y, (F.filter fun x => id x=y).card≤1 := by
    intro y
    exact card_le_one.mpr fun _ h _ g => (mem_filter.mp h).2.trans (mem_filter.mp g).2.symm
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (Z.card*fee n) (fun t ht => ?_)).trans_eq
  · rw [smul_eq_mul,card_range]
  exact (StripInverse.capacity one t Z).trans (Nat.mul_le_mul_left _
    (by rw [one_mul]; unfold fee; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) (by have := mem_range.mp ht;omega))))

theorem pack {I : Finset (ℕ × ℕ)} {F : ℕ × ℕ → Finset ℕ} {N : ℕ × ℕ → ℕ}
    (a : ∀ i∈I, N i*(I.card*N i*fee (N i)) < (F i).card) :
    ∃ f : ℕ × ℕ → ℕ, (∀ i∈I, f i∈F i) ∧
      ∀ i∈I, ∀ j∈I, i≠j → Disjoint (trace (N i) (f i)) (trace (N j) (f j)) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨i,hi,top⟩ := exists_max_image I N ne
    let J := I.erase i
    have ss : J ⊂ I := erase_ssubset hi
    have c := card_le_card ss.1
    obtain ⟨f,s,g⟩ := ih J ss (fun j hj => lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))) (a j (ss.1 hj)))
    let Z := J.biUnion (fun j => trace (N j) (f j))
    have b : Z.card≤I.card*N i := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (N i) (fun j hj =>
        card_image_le.trans ((card_range _).le.trans (top _ (ss.1 hj))))).trans
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ c
    obtain ⟨x,h,v⟩ := not_subset.mp (show ¬F i⊆(F i).filter (fun x => ¬Disjoint (trace (N i) x) Z)
      from fun m => (a i hi).not_ge ((card_le_card m).trans ((price _ _ _).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)))))
    have q : ∀ j∈J, Disjoint (trace (N i) x) (trace (N j) (f j)) := by
      intro j hj
      exact Disjoint.mono_right (show trace (N j) (f j) ⊆ Z from fun _ m => mem_biUnion.mpr ⟨j,hj,m⟩)
        (of_not_not fun l => v (mem_filter.mpr ⟨h,l⟩))
    have old : ∀ j∈J, Function.update f i x j = f j := fun _ hj =>
      Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [← insert_erase hi]
    refine ⟨Function.update f i x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [Function.update_self]
      rw [old j hj]
      exact s j hj
    intro j hj k hk bad
    rcases mem_insert.mp hj with rfl|mj <;> rcases mem_insert.mp hk with rfl|mk
    · contradiction
    · rw [Function.update_self,old k mk]
      exact q k mk
    · rw [old j mj,Function.update_self]
      exact (q j mj).symm
    rw [old j mj,old k mk]
    exact g j mj k mk bad
#print axioms pack
end
end IslandPortPostFork
