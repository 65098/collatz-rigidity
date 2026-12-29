import RecordDyadic
import RecordCandidate
import RecordShare

/-! Uniform in every choice of the first-entrance depths. -/
namespace RecordInput
open Finset Q1Retention CrossScale RecordShare
noncomputable section
variable {x K : ℕ} {B : Finset ℕ} {i j : ℕ → ℕ}

theorem tail (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    (m : ∀ b ∈ B, 2^(100*K) ≤ z b (j (i b))) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤
      RecordBound.C * 6500000 * (999/1000:ℝ)^K := by
  have p := RecordBound.base_pos.le.trans RecordBound.le_C
  apply (share h a).trans
  rw [mul_assoc RecordBound.C]
  apply mul_le_mul_of_nonneg_left _ p
  let A := B.image (fun b => z b (j (i b)))
  have u : ∀ y ∈ A, 2^(100*K) ≤ id y := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact m b hb
  apply le_trans (RecordDyadic.tail id (by norm_num : (0:ℝ) ≤ 65) u ?_)
  · norm_num
  intro L D d g
  apply RecordShell.mass h (fun y hy => g y hy)
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (d hy)
  exact RecordCandidate.cover (a b hb).1 (a b hb).2 _

theorem missed (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    (m : ∀ b ∈ B, ∀ y d, y%2=1 → enters x y (i b) d → d ≤ j (i b) → 2^(100*K) ≤ y) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤
      RecordBound.C * 6500000 * (999/1000:ℝ)^K := by
  apply tail h a
  intro b hb
  obtain ⟨o,c⟩ := a b hb
  exact m b hb _ _ (PeriodSpine.oddIter (by omega) o _) (cut c)
    (by have := time b (j (i b)); omega)

#print axioms tail
#print axioms missed
end
end RecordInput
