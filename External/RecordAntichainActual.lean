import RecordAntichain
import RootGapMass

/-! Actual starting points of pairwise incomparable inverse paths.
The clocks may be chosen separately at every starting point. -/
namespace RecordAntichain
open Finset UnitWord RecordEncode Q1Retention
noncomputable section

theorem tight {w : List ℕ} {y : ℕ} (h : legal y w) (s : slow 0 w) :
    (y:ℝ)-factor w.length w.sum * endpoint y w ≤ 2 := by
  have g (n : ℕ) : (∑ j ∈ range n, (6/7:ℝ)^(j+1)) + 6*(6/7:ℝ)^n = 6 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,pow_succ _ n]
      linarith only [ih]
  rw [RootGap.gapSum h,div_le_iff₀ (by norm_num)]
  refine le_trans (b:=∑ j ∈ range w.length, (6/7:ℝ)^(j+1)) ?_ ?_
  · apply sum_le_sum
    intro j hj
    simpa only [pow_zero,mul_one] using shrink (s (j+1) (mem_range.mp hj))
  · linarith only [g w.length,show 0 ≤ (6/7:ℝ)^w.length by positivity]

variable {B : Finset ℕ} {y : ℕ} {t : ℕ → ℕ}

def apart (B : Finset ℕ) (t : ℕ → ℕ) :=
  ∀ b ∈ B, ∀ c ∈ B, t b < t c → S^[t c-t b] c ≠ b

theorem actual (p : apart B t) (a : ∀ b ∈ B,
    b%2=1 ∧ b%3≠0 ∧ S^[t b] b=y ∧ slow 0 (word b (t b))) :
    (∑ b ∈ B, factor (t b) (word b (t b)).sum) ≤ C := by
  let W := fun b => word b (t b)
  have len (b) : (W b).length=t b := RecordEncode.length ..
  have e (b) (hb : b ∈ B) : endpoint y (W b) = b ∧ legal y (W b) := by
    rw [←(a b hb).2.2.1]
    exact decode_word (a b hb).1 _
  have d : Set.InjOn W B := by
    intro b hb c hc f
    exact (e b hb).1.symm.trans ((congrArg (endpoint y) f).trans (e c hc).1)
  have v : free (B.image W) := by
    intro u hu w hw pre
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    have l : t b ≤ t c := by simpa only [len] using pre.length_le
    have r := List.prefix_iff_eq_take.mp pre
    rw [len] at r
    rcases l.eq_or_lt with h|h
    · rwa [h,List.take_of_length_le (len c).le] at r
    have z := RootGap.location (a c hc).1 h.le
    rw [(a c hc).2.2.1] at z
    apply False.elim
    apply p b hb c hc h
    exact z.symm.trans ((congrArg (endpoint y) r.symm).trans (e b hb).1)
  have k := mass (y:=y) v (by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    exact ⟨(e b hb).2,(a b hb).2.2.2,by rw [(e b hb).1]; exact (a b hb).2.1⟩)
  rw [sum_image d] at k
  simpa only [len] using k

theorem card {X : ℕ} (r : 4≤y) (p : apart B t)
    (a : ∀ b ∈ B, b%2=1 ∧ b%3≠0 ∧ S^[t b] b=y ∧ slow 0 (word b (t b)))
    (u : ∀ b ∈ B, b<2*X) :
    (B.card:ℝ) * y ≤ 4*C*X := by
  have l : (4:ℝ) ≤ y := by exact_mod_cast r
  have g := mul_le_mul_of_nonneg_right (actual p a) (by positivity : (0:ℝ) ≤ 4*X)
  rw [sum_mul] at g
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (g.trans_eq (by ring))
  apply sum_le_sum
  intro b hb
  obtain ⟨o,_,e,s⟩ := a b hb
  obtain ⟨f,h⟩ := decode_word o (t b)
  have m := tight h s
  rw [RecordEncode.length,e] at m
  rw [e] at f
  rw [f] at m
  have q : (b:ℝ) < 2*X := by exact_mod_cast u b hb
  have d := mul_le_mul_of_nonneg_left q.le (factor_pos (t b) (word b (t b)).sum).le
  linarith only [l,m,d]

#print axioms card
#print axioms tight
#print axioms actual
end
end RecordAntichain
