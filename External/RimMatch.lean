import RimAnchor
namespace RimMatch
open Finset Classical CrossScale NetGraph ScaleAtom ScaleJoin RimAnchor RimLaw RimStay RimRate
open Filter Topology
noncomputable section
variable {N m a : ℕ} {A : Finset ℕ} {ε : ℝ}

def share (N : ℕ) (A : Finset ℕ) := ((joins A).card:ℝ)/N

theorem shut (u : legal N A) (w : ∀ x ∈ A, 2^(4*m) ≤ x) :
    closed (fun x => x ∈ A) m N := by
  exact fun x p => ⟨w x p,fun v => (u.2.2.2 x (mem_range.mp (u.1 p)) v).mpr p⟩

theorem missing (u : legal N A) (w : ∀ x < 2^(4*m), basin a x → x ∈ A) :
    closed (fun x => x<N ∧ basin a x ∧ x ∉ A) m N := by
  intro x v
  exact ⟨le_of_not_gt (fun q => v.2.2 (w _ q v.2.1)),fun l => ⟨l,
    (stable a x).mpr v.2.1,fun h => v.2.2 ((u.2.2.2 x v.1 l).mp h)⟩⟩

theorem remote (p : 0<ε) :
    ∃ H : ℕ, ∀ᶠ N in atTop, ∀ B, atom N B → (∀ y ∈ B, H ≤ y) → share N B < ε := by
  obtain ⟨m,g⟩ := (RimUniform.small (half_pos p)).exists
  refine ⟨2^(4*m),?_⟩
  filter_upwards [g,RimUniform.negligible (half_pos p) (clock m)] with N v k
  intro B u w
  let S := RimUniform.group N m (fun x => x ∈ B)
  have f : joins B ⊆ S ∪ RimUniform.near B N (clock m) := by
    intro x a
    have b := (mem_filter.mp a).1
    by_cases h : safe N (clock m) x
    · exact mem_union_left _ (mem_filter.mpr ⟨u.1.1 b,b,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,h⟩)
  have r : ((joins B).card:ℝ) ≤ S.card + ((RimUniform.near B N (clock m)).card:ℝ) :=
    by exact_mod_cast (card_le_card f).trans (card_union_le ..)
  apply (div_le_div_of_nonneg_right r (Nat.cast_nonneg N)).trans_lt
  rw [add_div]
  exact (add_lt_add (v _ (shut u.1 w)) (k B u)).trans_eq (add_halves ε)

theorem compare (a : ℕ) (p : 0<ε) :
    ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ B, atom N B → a ∈ B →
      |share N B - ((pool (basin a) N (clock m)).card:ℝ)/N| < ε := by
  filter_upwards [RimUniform.small p] with m g
  filter_upwards [g,attach a (2^(4*m)),RimUniform.negligible p (clock m)] with N v r k
  intro B u b
  let S := pool (basin a) N (clock m)
  let Q := fun x => x<N ∧ basin a x ∧ x ∉ B
  have f : joins B ⊆ S ∪ RimUniform.near B N (clock m) := by
    intro x z
    obtain ⟨l,y⟩ := mem_filter.mp z
    by_cases h : safe N (clock m) x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨u.1.1 l,y,h⟩,subset u b x l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨l,h⟩)
  have j : S ⊆ joins B ∪ RimUniform.group N m Q := by
    intro x z
    obtain ⟨l,y⟩ := mem_filter.mp z
    obtain ⟨t,e,h⟩ := mem_filter.mp l
    by_cases g : x ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨g,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨t,⟨mem_range.mp t,y,g⟩,h⟩)
  have l : ((joins B).card:ℝ) ≤ S.card + ((RimUniform.near B N (clock m)).card:ℝ) :=
    by exact_mod_cast (card_le_card f).trans (card_union_le ..)
  have t : (S.card:ℝ) ≤ (joins B).card + ((RimUniform.group N m Q).card:ℝ) :=
    by exact_mod_cast (card_le_card j).trans (card_union_le ..)
  have i := div_le_div_of_nonneg_right l (Nat.cast_nonneg N)
  have o := div_le_div_of_nonneg_right t (Nat.cast_nonneg N)
  rw [add_div] at i o
  have d := v Q (missing u.1 (r B u.1 b))
  rw [abs_lt,share]
  constructor <;> linarith only [i,o,k B u,d]
#print axioms compare
end
end RimMatch
