import EventualFloorFlow
import EventualDensity
import UnitUniform

/-! Every distinct unit exit contributes its reciprocal weight to the
uncorrected charge of the high part of an invariant colour. -/
namespace FloorRayBudget
open scoped Classical
open Finset Filter CrossScale StreamEdge EventualFloorFlow NetSum
variable {N b : ℕ} {G : ℕ → Prop} {A : Finset ℕ}

theorem nonneg (h : ∀ x, G (T x) ↔ G x) (N : ℕ) :
    0 ≤ EventualNet.corrected (fun x => G x ∧ high N x) := by
  have q : ∀ᶠ x in atTop, (G (T x) ∧ high N (T x)) ↔ (G x ∧ high N x) := by
    filter_upwards [stable N] with x p
    exact and_congr (h x) p
  have d := EventualDensity.density (P:=fun x => G x ∧ high N x) q
  have g := ge_of_tendsto d (Eventually.of_forall fun n => (ScaleCount.unit _ n).1)
  rw [le_div_iff₀ ScaleLog.pos] at g
  linarith

theorem exits (h : ∀ x, G (T x) ↔ G x)
    (a : ∀ b ∈ A, G b ∧ exit N b) :
    (∑ b ∈ A, mass b) ≤ net (fun x => G x ∧ high N x) := by
  have d := nonneg h N
  rw [correctedOn h, sub_nonneg, ← sum_filter] at d
  apply le_trans _ d
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr (a b hb).2.1,a b hb⟩
  intro b _ _
  exact div_nonneg (pos ..) (by positivity)

theorem weighted (h : ∀ x, G (T x) ↔ G x)
    (a : ∀ b ∈ A, G b ∧ exit N b ∧ b%3≠0) :
    (∑ b ∈ A, UnitUniform.eta / (b:ℝ)) ≤ net (fun x => G x ∧ high N x) := by
  apply le_trans _ (exits h (A:=A) fun b v => ⟨(a b v).1,(a b v).2.1⟩)
  apply sum_le_sum
  intro b hb
  exact div_le_div_of_nonneg_right (UnitUniform.floor _ b (a b hb).2.2) (by positivity)

theorem multi (h : ∀ x, G (T x) ↔ G x)
    (a : ∀ b ∈ A, G b ∧ exit N b ∧ b%3≠0) :
    (A.card:ℝ) * UnitUniform.eta ≤ N * net (fun x => G x ∧ high N x) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted h a) (Nat.cast_nonneg N))
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro b hb
  have t := (a b hb).2.2
  have p : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have q : (b:ℝ) ≤ N := Nat.cast_le.mpr (a b hb).2.1.1.le
  rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
  exact mul_le_mul_of_nonneg_right q UnitUniform.eta_pos.le

theorem single (h : ∀ x, G (T x) ↔ G x) (g : G b) (e : exit N b) (u : b%3≠0) :
    UnitUniform.eta ≤ N * net (fun x => G x ∧ high N x) := by
  simpa using multi (N:=N) (A:={b}) h (by simpa using And.intro g (And.intro e u))

#print axioms weighted
#print axioms multi
#print axioms single
end FloorRayBudget
