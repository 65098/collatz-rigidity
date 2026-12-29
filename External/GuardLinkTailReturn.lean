-- Lean 4.30.0-rc2. A synchronized fiber meets any infinite forward path in at most L+1 values.
import GuardLinkSharpLong
import ForestReverseResult
namespace GuardLinkTailReturn
open CrossScale Clock24 Finset Classical
theorem loop {x a b c L : ℕ} (B : a+L≤b) (C : a+L≤c)
    (u : run x (a+L)=run x (b+L)) (v : run x (a+L)=run x (c+L)) :
    run x b=run x c := by
  have h := congrArg (fun z => run z (b-(a+L))) v
  have k := congrArg (fun z => run z (c-(a+L))) u
  simp only [←shifted,Nat.add_sub_of_le B,Nat.add_sub_of_le C] at h k
  rw [h,k,show c+L+(b-(a+L))=b+L+(c-(a+L)) by omega]

theorem cap {ι : Type} (S : Finset ι) (x L : ℕ) (f : ι → ℕ)
    (inj : Set.InjOn (fun i => run x (f i)) S)
    (same : ∀ i∈S,∀ j∈S,run x (f i+L)=run x (f j+L)) :
    S.card≤L+1 := by
  rcases S.eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨i,I,m⟩ := exists_min_image S f h
  let g := fun j => min (f j-f i) L
  have t : Set.InjOn g S := by
    intro j J k K E
    apply inj J K
    change run x (f j)=run x (f k)
    have := m j J
    have := m k K
    unfold g at E
    by_cases r : f j=f k
    · rw [r]
    exact loop (a:=f i) (L:=L) (by omega) (by omega) (same _ I _ J) (same _ I _ K)
  rw [←card_image_of_injOn t,←card_range (L+1)]
  apply card_le_card
  intro j J
  obtain ⟨k,K,rfl⟩ := mem_image.mp J
  exact mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..))

theorem visits {ι : Type} (S : Finset ι) (x L : ℕ) (Y : ι → ℕ)
    (inj : Set.InjOn Y S) (same : ∀ i∈S,∀ j∈S,run (Y i) L=run (Y j) L) :
    (S.filter (fun i => ∃ t,run x t=Y i)).card≤L+1 := by
  let A := S.filter (fun i => ∃ t,run x t=Y i)
  have h (i) (I : i∈A) := (mem_filter.mp I).2
  choose! f e using h
  have sub : A⊆S := filter_subset ..
  apply cap A x L f
  · intro i I j J H
    exact inj (sub I) (sub J) ((e i I).symm.trans (H.trans (e j J)))
  intro i I j J
  rw [shifted,shifted,e i I,e j J]
  exact same i (sub I) j (sub J)
#print axioms visits
end GuardLinkTailReturn
