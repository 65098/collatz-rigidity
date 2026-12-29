import NearGap
import NearMixBound
import RecordEncode

/-! Uniform cubic total weight over near-critical inverse paths. -/
namespace NearGap
open Finset UnitWord StreamEdge UnitBudgetWords Q1Retention
noncomputable section
variable {L n y : ℕ} {A : Finset (List ℕ)}

theorem bound (l : 0<L)
    (a : ∀ w ∈ A, w.length=n ∧ (∀ z ∈ w, 0<z) ∧ decay L w) (y : ℕ) :
    op A (rho 0) y ≤ 4 * NearMix.C * (L:ℝ)^3 := by
  apply (NearMix.bound l (by positivity) (admissible l a y)).trans
  have p := NearMix.base_pos.le.trans NearMix.le_C
  have u : (1:ℝ) ≤ L := by exact_mod_cast l
  have v : 3*(L:ℝ)+1 ≤ 4*L := by linarith only [u]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v p)
    (by positivity : (0:ℝ) ≤ (L:ℝ)^2)).trans_eq (by ring)

theorem mass (l : 0<L)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ decay L w) :
    (∑ w ∈ A, factor n w.sum) ≤ 4 * NearMix.C * (L:ℝ)^3 := by
  apply le_trans _ (bound l (n:=n) (A:=A) (by
    intro w hw
    obtain ⟨u,b,d⟩ := h w hw
    exact ⟨b,CapVirtual.positive u,d⟩) y)
  apply le_of_eq
  apply sum_congr rfl
  intro w hw
  rw [kernel,if_pos (h w hw).1,PeriodPath.init,mul_one,(h w hw).2.1]

theorem actual {B : Finset ℕ} (l : 0<L)
    (a : ∀ b ∈ B, b%2=1 ∧ S^[n] b=y ∧ decay L (RecordEncode.word b n)) :
    (∑ b ∈ B, weight b n / b) ≤ 4 * NearMix.C * (L:ℝ)^3/y := by
  let W := fun b => RecordEncode.word b n
  have e (b) (hb : b ∈ B) : endpoint y (W b)=b := by
    rw [←(a b hb).2.1]
    exact (RecordEncode.decode_word (a b hb).1 n).1
  have d : Set.InjOn W B := by
    intro b hb c hc f
    exact (e b hb).symm.trans ((congrArg (endpoint y) f).trans (e c hc))
  have k := mass (A:=B.image W) (n:=n) (y:=y) l (by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨o,f,g⟩ := a b hb
    refine ⟨?_,RecordEncode.length b n,g⟩
    rw [←f]
    exact (RecordEncode.decode_word o n).2)
  rw [sum_image d] at k
  apply le_trans _ (div_le_div_of_nonneg_right k (by positivity))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro b hb
  rw [←(a b hb).2.1]
  exact RecordEncode.exact (a b hb).1 n

#print axioms bound
#print axioms mass
#print axioms actual
end
end NearGap
