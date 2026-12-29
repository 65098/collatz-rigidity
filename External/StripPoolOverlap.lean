-- Lean 4.30.0-rc2. Sharpen ForestWordOverlap by bounding the diagonal with the row size.
-- Remove the last D incidences of every word before taking any intersections.
import StripPoolBlind
import ForestWordOverlap
namespace StripPoolOverlap
open Finset Classical
noncomputable section
def next (V : Finset ℕ) (S : ℕ → Finset ℕ) (i y : ℕ) :=
  V.filter fun j => i<j ∧ y∈S j
def live (V : Finset ℕ) (S : ℕ → Finset ℕ) (D i : ℕ) :=
  (S i).filter fun y => D≤(next V S i y).card
theorem loss (V U : Finset ℕ) (S : ℕ → Finset ℕ) (D : ℕ) (p : ∀ i∈V,S i⊆U) :
    ∑ i∈V,(S i \ live V S D i).card ≤ U.card*D := by
  let A := fun i => S i \ live V S D i
  have same (i) (u : i∈V) : A i = U.filter (fun y => y∈A i) := by
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨p i u (mem_sdiff.mp h).1,h⟩,fun h => (mem_filter.mp h).2⟩
  change ∑ i∈V,(A i).card≤_
  rw [sum_congr rfl (fun i u => congrArg card (same i u))]
  simp_rw [card_filter]
  rw [sum_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y _
  rw [←card_filter]
  let B := V.filter fun i => y∈A i
  rcases B.eq_empty_or_nonempty with h|h
  · rw [show (V.filter fun i => y∈A i)=∅ from h];simp
  let i := B.min' h
  have u : i∈B := min'_mem .. 
  have t := mem_sdiff.mp (mem_filter.mp u).2
  have b : (next V S i y).card<D := lt_of_not_ge fun l => t.2 (mem_filter.mpr ⟨t.1,l⟩)
  have sub : B ⊆ insert i (next V S i y) := by
    intro j v
    have l : i≤j := min'_le _ _ v
    obtain ⟨c,d⟩ := mem_filter.mp v
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun e =>
      mem_filter.mpr ⟨c,lt_of_le_of_ne l (Ne.symm e),(mem_sdiff.mp d).1⟩)
  exact (card_le_card sub).trans ((card_insert_le ..).trans b)

theorem sharpen (V U : Finset ℕ) (S : ℕ → Finset ℕ) (L K : ℕ)
    (p : ∀ i∈V,S i⊆U ∧ (S i).card≤L)
    (m : V.card*L≤2*∑ i∈V,(S i).card)
    (h : 4*(U.card*(K*V.card+L))<V.card*L^2) :
    ∃ i∈V, ∃ j∈V, i≠j ∧ K<(S i∩S j).card := by
  by_contra! small
  let W := fun x => V.filter fun i => x∈S i
  have swap (g : ℕ → ℕ) :
      (∑ x∈U, (W x).card*g x) = ∑ i∈V, ∑ x∈S i, g x := by
    simp_rw [← smul_eq_mul,← sum_const,W,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i u
    rw [← sum_filter, show (U.filter fun x => x∈S i) = S i from by
      ext x
      exact mem_filter.trans ⟨And.right,fun b => ⟨(p i u).1 b,b⟩⟩]
  have lo : V.card*L ≤ 2*(∑ x∈U, (W x).card) := by
    have e := swap (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rwa [e]
  have row (i) (u : i∈V) : (∑ x∈S i, (W x).card) ≤ K*V.card+L := by
    simp_rw [W,card_filter]
    rw [sum_comm,← sum_erase_add _ _ u]
    apply Nat.add_le_add
    · rw [mul_comm,← smul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset (erase_subset i V))
      apply sum_le_sum
      intro j v
      rw [← card_filter,show (S i).filter (fun x => x∈S j) = S i∩S j by ext; simp]
      exact small i u j (mem_erase.mp v).2 (mem_erase.mp v).1.symm
    rw [← card_filter]
    exact (card_filter_le ..).trans (p i u).2
  have hi : (∑ x∈U,(W x).card^2) ≤ V.card*(K*V.card+L) := by
    simp_rw [pow_two]
    rw [swap (fun x => (W x).card),← smul_eq_mul,← sum_const]
    exact sum_le_sum row
  have pos : 0<V.card := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  apply (Nat.mul_lt_mul_of_pos_left h pos).not_ge
  rw [show V.card*(V.card*L^2)=(V.card*L)^2 by ring]
  apply (Nat.pow_le_pow_left lo 2).trans
  rw [mul_pow,show (2:ℕ)^2=4 by decide,
    show V.card*(4*(U.card*(K*V.card+L)))=4*(U.card*(V.card*(K*V.card+L))) by ring]
  apply Nat.mul_le_mul_left
  apply le_trans sq_sum_le_card_mul_sum_sq
  simp only [Nat.cast_id]
  exact Nat.mul_le_mul_left _ hi

theorem overlap (V U : Finset ℕ) (S : ℕ → Finset ℕ) (L K D : ℕ)
    (p : ∀ i∈V,S i⊆U ∧ L≤(S i).card)
    (m : 2*(U.card*D)≤V.card*L)
    (h : 4*(U.card*(K*V.card+L))<V.card*L^2) :
    ∃ i∈V, ∃ j∈V, i≠j ∧ K<(live V S D i ∩ live V S D j).card := by
  choose! T t r using fun i u => le_card_iff_exists_subset_card.mp (p i u).2
  have sub (i) (u : i∈V) := (t i u).trans (p i u).1
  have g : V.card*L≤2*∑ i∈V,(live V T D i).card := by
    have e : ∑ i∈V,((T i \ live V T D i).card+(live V T D i).card) = V.card*L := by
      rw [←smul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro i u
      rw [card_sdiff_add_card_eq_card (show live V T D i⊆T i from filter_subset ..),r i u]
    rw [sum_add_distrib] at e
    have := loss V U T D sub;omega
  have f (i) (u : i∈V) : live V T D i⊆live V S D i := by
    intro y v
    obtain ⟨a,b⟩ := mem_filter.mp v
    refine mem_filter.mpr ⟨t i u a,b.trans (card_le_card ?_)⟩
    intro j r
    obtain ⟨k,l,d⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨k,l,t j k d⟩
  obtain ⟨i,u,j,v,e,b⟩ := sharpen V U (live V T D) L K
    (fun i u => ⟨(filter_subset ..).trans (sub i u),(card_filter_le ..).trans (r i u).le⟩) g h
  exact ⟨i,u,j,v,e,b.trans_le (card_le_card (inter_subset_inter (f i u) (f j v)))⟩
#print axioms loss
#print axioms sharpen
#print axioms overlap
end
end StripPoolOverlap
