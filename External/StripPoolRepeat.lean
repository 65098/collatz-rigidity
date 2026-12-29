-- Lean 4.30.0-rc2. Delete the terminal occurrences twice. Anchor at one row before choosing more groups.
import StripPoolFrequent
namespace StripPoolRepeat
open Finset Classical StripPoolOverlap
noncomputable section
theorem block (V U : Finset ℕ) (S : ℕ → Finset ℕ) (L D d t : ℕ)
    (p : ∀ i∈V, S i⊆U ∧ 2*L≤(S i).card)
    (h : U.card*d+U.card*D≤V.card*L) (b : V.card≤2^t*D)
    (v : 0<V.card) (z : 0<L) (o : 0<D) :
    ∃ i∈V, ∀ m : ℕ, m*2≤D → ∃ E⊆V,E.card=m+1 ∧ i∈E ∧
    ∃ Y : Finset ℕ,L≤Y.card*2^(m*(t+1)) ∧
      ∀ y∈Y,∀ x∈E,y∈live V S d x := by
  let A := live V S d
  let B := live V A D
  have sub (i) (u : i∈V) : A i⊆U := (filter_subset ..).trans (p i u).1
  have eq (i) (u : i∈V) : 2*L≤(S i \ A i).card+(A i \ B i).card+(B i).card := by
    rw [add_assoc,card_sdiff_add_card_eq_card (show B i⊆A i from filter_subset ..),
      card_sdiff_add_card_eq_card (show A i⊆S i from filter_subset ..)]
    exact (p i u).2
  have area : V.card*L≤∑ i∈V,(B i).card := by
    have e := sum_le_sum eq
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul, mul_left_comm _ 2] at e
    have a : ∑ i∈V,(S i \ A i).card ≤ U.card*d := loss V U S d (fun i u => (p i u).1)
    have c : ∑ i∈V,(A i \ B i).card ≤ U.card*D := loss V U A D sub
    omega
  obtain ⟨i,g,r⟩ := exists_max_image V (fun i => (B i).card) (card_pos.mp v)
  have big : L≤(B i).card := Nat.le_of_mul_le_mul_left
    (area.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum r)) v
  refine ⟨i,g,?_⟩
  intro m k
  obtain ⟨E,s,e,Y,w,l,u⟩ := ForestCommonMany.many (B i) V (fun y => next V A i y) D t m
    (z.trans_le big) k o b (fun y y0 => ⟨filter_subset ..,(mem_filter.mp y0).2⟩)
  have ne : Y.Nonempty := card_pos.mp (by
    by_contra! y;rw [Nat.eq_zero_of_le_zero y,zero_mul] at l;omega)
  obtain ⟨y,y0⟩ := ne
  have no : i∉E := fun q => (lt_irrefl _) (mem_filter.mp (u y y0 q)).2.1
  refine ⟨insert i E,insert_subset g s,by rw [card_insert_of_notMem no,e],mem_insert_self ..,
    Y,big.trans l,?_⟩
  intro j t x g
  rcases mem_insert.mp g with rfl|r
  · exact (mem_filter.mp (w t)).1
  exact (mem_filter.mp (u j t r)).2.2
#print axioms block
end
end StripPoolRepeat
