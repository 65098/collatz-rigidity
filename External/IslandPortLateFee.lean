-- Lean 4.30.0-rc2. Several overlapping grids per first ancestor; no multiplicity across ancestors.
import IslandPortEarliestFee
namespace IslandPortLateFee
open IslandPortEarliestFee IslandPortJointFresh IslandPortMulti IslandPortSubgrid
open GuardSourceTower IslandPortThin Classical
noncomputable section

def cost (h j : ℕ) (A : Finset ℕ) (c : ℝ) :=
  A = ∅ ∧ c=0 ∨
  ∃ L B D I J, ∃ (Y : Finset ℕ) (f : ℕ → ℕ),
    Grid j L B D A I J ∧ 0<L ∧ h+1+ForestSparse.span h+L≤j/16 ∧
    (∀ y∈A, f y∈Y) ∧
    (∀ y∈A, ∀ z∈A, f y=f z → (∀ i<B, top I J y i=top I J z i) →
      ∀ i<B, y%2^(top I J y i-L)=z%2^(top I J y i-L) →
      |val D I J y i-val D I J z i|<1/2^L) ∧
    c=(Y.card:ℝ)*(j+2).choose B/2^(B*L)

theorem one {h j x : ℕ} {A : Finset ℕ} {c : ℝ} (p : x∈base h)
    (s : ∀ y∈A, y%2^(h+1)=x) (v : cost h j A c) :
    ((h.log2:ℝ)+1)*((A.card:ℝ)/2^(j-h))≤c := by
  rcases v with ⟨rfl,rfl⟩ | ⟨L,B,D,I,J,Y,f,g,l,t,u,e,rfl⟩
  · simp
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast joint (w:=0) (M:=0) (d:=0) p g l t s Y f u e

def billed (h x j : ℕ) (A : Finset ℕ) (b : ℝ) :=
  ∃ (U : Finset ℕ) (G : ℕ → Finset ℕ) (c : ℕ → ℝ),
    A ⊆ U.biUnion G ∧ (∀ i∈U, cost h j (G i) (c i) ∧
      ∀ y∈G i, y%2^(h+1)=x) ∧ (∑ i∈U, c i) ≤ b

theorem many {h j x : ℕ} {A : Finset ℕ} {b : ℝ} (p : x∈base h)
    (v : billed h x j A b) : ((h.log2:ℝ)+1)*((A.card:ℝ)/2^(j-h))≤b := by
  obtain ⟨U,G,c,s,z,a⟩ := v
  apply le_trans _ a
  apply le_trans _ (Finset.sum_le_sum (s:=U) (fun i e => one p (z i e).2 (z i e).1))
  rw [← Finset.mul_sum,← Finset.sum_div,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card s).trans Finset.card_biUnion_le)) (by positivity)) (by positivity)

def long (T : ℕ → ℕ) (S : Pool) (j : ℕ) := (S j).filter (Late base T j)
def lane (T : ℕ → ℕ) (S : Pool) (h x j : ℕ) :=
  (S j).filter fun y => T h≤j ∧ y%2^(h+1)=x

theorem paid {T : ℕ → ℕ} {S : Pool} {C : ℝ} (a : Monotone T) (c : 0≤C)
    (b : ℕ → ℕ → ℕ → ℝ)
    (v : ∀ h, ∀ x∈low base 0 h, ∀ j≥h, billed h x j (lane T S h x j) (b h x j))
    (q : ∀ h, ∀ x∈low base 0 h, ∀ H,
      (∑ j∈(Finset.range H).filter (fun j => h≤j), b h x j) ≤ ((h.log2:ℝ)+1)*C) :
    Summable (mass (long T S)) := by
  apply summable_of_sum_range_le (c:=C) (fun _ => by unfold mass;positivity)
  intro H
  apply IslandPortEarliestFee.cap (P:=base) (A:=lane T S) (fun h => Finset.sdiff_subset.trans (GuardBloomCost.fitsPool h)) c
  · intro h x p N
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<h.log2+1)
    unfold amount
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun j t => many (Finset.mem_filter.mp p).1
      (v h x p j (Finset.mem_filter.mp t).2))).trans (q h x p N)
  intro j y m
  obtain ⟨u,l⟩ := Finset.mem_filter.mp m
  obtain ⟨h,f,g,t⟩ := IslandPortEarliestFee.first a l
  exact ⟨h,f,_,t,Finset.mem_filter.mpr ⟨u,g,rfl⟩⟩
#print axioms paid
end
end IslandPortLateFee
