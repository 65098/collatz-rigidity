-- Lean 4.30.0-rc2. Quantified missing pairs in the same costly nonpivot cluster.
import IslandPortRatioLoss
namespace IslandPortRatioObstruction
open IslandPortRatioLoss IslandPortRatioCluster IslandPortRatioTicks
open GuardDualTable GuardLinkFan GuardLinkCost GuardLinkTwinKeys GuardLinkLocalBins
open ForestLocalScarcity Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z C q : ℕ}
variable {D : ℕ → Port n}
theorem forced (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F) (w : StripRichRect.Box F j r k L R)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (p : 1<N n)
    (u : (used R D).card≤C*(N n-1)) (c : 0<C) (b : 2*C*q<R.card) :
    ∃ y∈used R D, ∃ V⊆R, R.card≤2*C*V.card ∧ q<V.card ∧
      (∀ v∈V, owner D v y ∧ v∉cheap F r k D R q) ∧
      (∀ v∈V,∀ x∈V,src (D v)≤src (D x)+span n (F.h r) (F.h k)) ∧
      2^(ticks D V (F.h k) (F.h r)).card ≤ 2^(n/4)*(2*C) ∧
      ∀ A⊆Ico (F.h k) (F.h r), V.card*2^A.card ≤
        2^(n/4)*(2*C)*(V.card+missing D (F.h k) (F.h r) A V) := by
  obtain ⟨y,f,V,m,r0,e,g,t0,o⟩ := IslandPortRatioCluster.forced a l d h p u c b
  let Δ := F.h r-F.h k
  let M := 2^(n/4)*(2*C)
  have z0 : 2^Δ≤M*V.card := by
    calc
      _ ≤ 2^(Δ-n/4+n/4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [pow_add]
        apply (Nat.mul_le_mul_right _ (w.2.2.2.1.trans r0)).trans
        unfold M;exact le_of_eq (by ring)
  refine ⟨y,f,V,m,r0,e,g,t0,?_,?_⟩
  · have v := (o V (Subset.refl _)).trans z0
    rw [mul_comm M] at v
    exact Nat.le_of_mul_le_mul_left v (by omega)
  intro A r1
  have z1 := (energy r1 o).trans (Nat.mul_le_mul_right _ z0)
  rw [pow_two,mul_assoc V.card,mul_comm M,mul_assoc V.card] at z1
  exact Nat.le_of_mul_le_mul_left z1 (by omega)
#print axioms forced
end
end IslandPortRatioObstruction
