-- Lean 4.30.0-rc2. A single common low forces either a small fiber or many missing links.
import IslandPortRatioBand
namespace IslandPortRatioMiss
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels IslandPortRatioSavings
open IslandPortRatioHalve IslandPortRatioBand GuardDualTable GuardLinkFan GuardLinkSuffix
open ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {H h G w : ℕ}

def Good (P : ℕ → Port n) (B : Finset (ℕ × ℕ)) (v u : ℕ) :=
  ∀ b∈B, ∃ j, b.1≤j ∧ j≤b.1+b.2 ∧ Nonempty (Link (P v) (P u) j)
def missed (P : ℕ → Port n) (V : Finset ℕ) (B : Finset (ℕ × ℕ)) (v : ℕ) :=
  V.filter fun u => u≠v ∧ (¬Good P B v u ∨ ¬Good P B u v)

theorem cover (P : ℕ → Port n) (B : Finset (ℕ × ℕ)) (V : Finset ℕ) :
    ∃ T⊆V, (∀ b∈B, Band P T b.1 b.2) ∧
    V⊆T.biUnion (fun v => insert v (missed P V B v)) := by
  let C := V.powerset.filter fun T => ∀ b∈B, Band P T b.1 b.2
  have e : ∅∈C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun b _ v t => by simp at t⟩
  obtain ⟨T,m,p⟩ := exists_max_image C Finset.card ⟨_,e⟩
  obtain ⟨u,g⟩ := mem_filter.mp m
  have d := mem_powerset.mp u
  refine ⟨T,d,g,?_⟩
  intro x t
  by_contra f
  have l : x∉T := fun q => f (mem_biUnion.mpr ⟨x,q,mem_insert_self _ _⟩)
  have r (v) (q : v∈T) : Good P B v x ∧ Good P B x v := by
    by_contra o
    have c : x≠v := fun h => l (h.symm ▸ q)
    exact f (mem_biUnion.mpr ⟨v,q,mem_insert_of_mem (mem_filter.mpr ⟨t,c,by tauto⟩)⟩)
  have y : insert x T∈C := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset t d),?_⟩
    intro b m v i z j k
    rcases mem_insert.mp i with rfl|iv <;> rcases mem_insert.mp j with rfl|jz
    · exact (k rfl).elim
    · exact (r z jz).2 b m
    · exact (r v iv).1 b m
    exact g b m v iv z jz k
  have := p _ y
  rw [card_insert_of_notMem l] at this;omega

theorem many {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z y : ℕ}
    (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (p : V.Nonempty) (u : ∀ v∈V, y∈lows (P v))
    (B : Finset (ℕ × ℕ))
    (s : ∀ T⊆V, (∀ b∈B, Band P T b.1 b.2) → Route P T (F.h k) (F.h r) G) :
    ∃ v∈V, V.card*2^G ≤ 2^(F.h r-F.h k)*((missed P V B v).card+1) := by
  obtain ⟨T,t,b,c⟩ := cover P B V
  obtain ⟨v,q,d⟩ := exists_max_image V (fun v => (missed P V B v).card) p
  have h : ∀ x∈T, ∃ i∈(P x).S, low (P x) i=y := fun x m => mem_image.mp (u x (t m))
  choose! i o using h
  have w := IslandPortRatioPairPack.bound a l (fun x m => g x (t m)) o (Subset.refl T) (s T t b)
  have e : V.card≤T.card*((missed P V B v).card+1) := by
    apply (card_le_card c).trans
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x m => (card_insert_le _ _).trans (Nat.add_le_add_right (d x (t m)) _)
  refine ⟨v,q,(Nat.mul_le_mul_right _ e).trans ?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ w
#print axioms many
end
end IslandPortRatioMiss
