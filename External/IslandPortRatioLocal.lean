-- Lean 4.30.0-rc2. Fractional routes on actual one-sided neighbours.
import IslandPortRatioMiss
import GuardLinkMean
namespace IslandPortRatioLocal
open IslandPortRatioHalve GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost
open ForestPivotPacking GuardLinkMean GuardLinkTwinKeys Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V W : Finset ℕ} {z y : ℕ}
variable {P : ℕ → Port n}
def Cover (P : ℕ → Port n) (K H : ℕ) (V : Finset ℕ) (b : ℕ) :=
  ∃ (I : Finset ℕ) (T : ℕ → Finset ℕ) (G : ℕ → ℕ) (m : ℕ), 0<m ∧
    (∀ v∈V, m≤(I.filter fun i => v∈T i).card) ∧
    (∀ i∈I, Route P (T i) K H (G i)) ∧ (∑ i∈I, 2^(H-K)/2^(G i))≤m*b

theorem localBound {b : ℕ} (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈W, Chosen F j r k L R z v (P v))
    (u : ∀ v∈W, y∈lows (P v)) (q : W⊆V) (c : Cover P (F.h k) (F.h r) V b) :
    W.card≤b := by
  obtain ⟨I,T,G,m,p,d,t,e⟩ := c
  apply Nat.le_of_mul_le_mul_left _ p
  apply le_trans _ e
  calc
    m*W.card ≤ ∑ v∈W, ∑ i∈I, if v∈T i then 1 else (0:ℕ) := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro v s
      rw [← sum_filter];simpa using d v (q s)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i s
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      let U := W.filter fun v => v∈T i
      have h : ∀ v∈U, ∃ x∈(P v).S, low (P v) x=y :=
        fun v m => mem_image.mp (u v (mem_filter.mp m).1)
      choose! f r0 using h
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      exact IslandPortRatioPairPack.bound a l (fun v m => g v (mem_filter.mp m).1)
        r0 (fun _ m => (mem_filter.mp m).2) (t i s)

def peers (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (V : Finset ℕ) (v : ℕ) :=
  (nearby F r k D V v).filter fun w => ¬Disjoint (lows (D v)) (lows (D w))

theorem witness {B : Finset ℕ} {b : ℕ → ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (g : ∀ v∈V, Chosen F j r k L B z v (P v))
    (f : ℕ → ℕ → ℕ) (fc : ∀ v∈V, GuardLinkPacked.cluster n (F.h k) (f v))
    (c : ∀ v∈V, Cover P (F.h k) (F.h r) (peers F r k P V v) (b v))
    (s : W⊆V) (p : W.Nonempty) (u : ∀ v∈W, y∈lows (P v)) :
    ∃ v∈W, W.card≤price F r k P V (b v) f v := by
  have h := fun v q => g v (s q)
  have own (v) (q : v∈W) : ∃ i∈(P v).S, low (P v) i=y := mem_image.mp (u v q)
  obtain ⟨w,q,t,e⟩ := GuardLinkPacked.pack a l d h own p
  have m : W⊆nearby F r k P V w := fun v r => mem_filter.mpr ⟨s r,t v r⟩
  have z0 : W⊆peers F r k P V w := fun v r =>
    mem_filter.mpr ⟨m r,not_disjoint_iff.mpr ⟨y,u w q,u v r⟩⟩
  exact ⟨w,q,le_min (card_le_card m) (le_min (e _ (fc w (s q)))
    (localBound a l h u z0 (c w (s q))))⟩
#print axioms witness
end
end IslandPortRatioLocal
