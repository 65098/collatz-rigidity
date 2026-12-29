-- Lean 4.30.0-rc2. The graph is formed from genuine nested boundaries.
-- All pairs of levels in one chain land inside their respective bipartite cores.
import StripGateAvoid
namespace StripGateCore
open StripGateAvoid StripGateBridge StripGateDual ForestGateFamily ForestGateUniversal
open GateTest Finset Classical
noncomputable section
abbrev Edges := Finset (ℕ × ℕ)
def row (S : Edges) (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) := S.filter fun q => f q=f p
def stable (D : ℕ) (S : Edges) := ∀ p∈S,
  D<(row S Prod.fst p).card ∧ D<(row S Prod.snd p).card
def vertices (S : Edges) := (S.image Prod.fst).card+(S.image Prod.snd).card
theorem thinner {S : Edges} {p} (m : p∈S) (f : ℕ × ℕ → ℕ) :
    ((S \ row S f p).image f).card < (S.image f).card := by
  apply card_lt_card
  refine ⟨image_subset_image sdiff_subset,fun u => ?_⟩
  obtain ⟨q,s,t⟩ := mem_image.mp (u (mem_image_of_mem f m))
  exact (mem_sdiff.mp s).2 (mem_filter.mpr ⟨(mem_sdiff.mp s).1,t⟩)
theorem peel (D : ℕ) (S : Edges) :
    ∃ T⊆S, stable D T ∧ (S \ T).card ≤ vertices S*D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : stable D S
    · exact ⟨S,Subset.rfl,a,by simp⟩
    unfold stable at a
    push Not at a
    obtain ⟨p,m,t⟩ := a
    have step (f : ℕ × ℕ → ℕ) (c : (row S f p).card≤D)
        (e : vertices (S \ row S f p)<vertices S) :
        ∃ T⊆S, stable D T ∧ (S \ T).card ≤ vertices S*D := by
      let W := S \ row S f p
      have u : W ⊂ S := ⟨sdiff_subset, fun s =>
        (mem_sdiff.mp (s m)).2 (mem_filter.mpr ⟨m,rfl⟩)⟩
      obtain ⟨T,b,d,k⟩ := ih W u
      refine ⟨T,b.trans sdiff_subset,d,?_⟩
      have z : S \ T ⊆ (W \ T) ∪ row S f p := by
        intro x j
        by_cases g : x∈row S f p
        · exact mem_union_right _ g
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,g⟩,
          (mem_sdiff.mp j).2⟩)
      apply ((card_le_card z).trans ((card_union_le _ _).trans (Nat.add_le_add k c))).trans
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ e
    by_cases v : D<(row S Prod.fst p).card
    · apply step Prod.snd (t v)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card (image_subset_image sdiff_subset)) (thinner m _)
    apply step Prod.fst (le_of_not_gt v)
    exact Nat.add_lt_add_of_lt_of_le (thinner m _) (card_le_card (image_subset_image sdiff_subset))

def gate (n : ℕ) := range (2^height n+1)
def graph (n h k : ℕ) : Edges :=
  (gate n ×ˢ gate n).filter fun p => ∃ y, bridge n h k y p.1 p.2
def degree (n h k : ℕ) :=
  2^(precision n+(h-k)) / ((2*(2^height n+1))*fee h)
def core (n h k : ℕ) := Classical.choose (peel (degree n h k) (graph n h k))
def deleted (n h k : ℕ) := graph n h k \ core n h k

theorem dense (n h k) :
    core n h k⊆graph n h k ∧ stable (degree n h k) (core n h k) ∧
    (deleted n h k).card≤vertices (graph n h k)*degree n h k :=
  Classical.choose_spec (peel (degree n h k) (graph n h k))

theorem trueEdge {n h k p} (e : p∈core n h k) :
    Converges p.1 ∧ ¬Converges p.2 ∧ ∃ y, bridge n h k y p.1 p.2 := by
  have v := (mem_filter.mp ((dense n h k).1 e)).2
  obtain ⟨y,t⟩ := v
  exact ⟨(colors t).2.2.1,(colors t).2.2.2,y,t⟩

theorem small : admissible deleted := by
  intro n _ h _ k _ _
  have l : (graph n h k).image Prod.fst ⊆ gate n := by
    intro x m
    obtain ⟨q,v,rfl⟩ := mem_image.mp m
    exact (mem_product.mp (mem_filter.mp v).1).1
  have r : (graph n h k).image Prod.snd ⊆ gate n := by
    intro x m
    obtain ⟨q,v,rfl⟩ := mem_image.mp m
    exact (mem_product.mp (mem_filter.mp v).1).2
  have b : vertices (graph n h k) ≤ 2*(2^height n+1) := by
    rw [two_mul]
    unfold gate at l r
    simpa only [card_range] using Nat.add_le_add (card_le_card l) (card_le_card r)
  apply (Nat.mul_le_mul_right _ ((dense n h k).2.2.trans (Nat.mul_le_mul_right _ b))).trans
  rw [mul_right_comm]
  exact Nat.mul_div_le _ _

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, ∃ (y : ℕ) (I : Finset ℕ), n<I.card ∧
      (∀ h∈I, InBlock h n ∧ prefixAt y h∈both h) ∧
      ∀ h∈I, ∀ k∈I, k<h → ∃ z v, bridge n h k (prefixAt y h) z v ∧
        (z,v)∈core n h k := by
  apply (StripGateAvoid.forced small bad).mono
  rintro n ⟨y,I,c,t,u⟩
  refine ⟨y,I,c,t,?_⟩
  intro h s k r l
  obtain ⟨z,v,e,m⟩ := u h s k r l
  refine ⟨z,v,e,by_contra fun a => m (mem_sdiff.mpr ⟨?_,a⟩)⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (colors e).1),
    mem_range.mpr (Nat.lt_succ_of_le (colors e).2.1)⟩,_,e⟩

#print axioms peel
#print axioms dense
#print axioms trueEdge
#print axioms small
#print axioms forced
end
end StripGateCore
