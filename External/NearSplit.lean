import NearGapMass
import ShellSlope

/-! A maximum of a multiplicative score splits an actual Syracuse path
into a near-critical inverse segment and a fast chronological segment. -/
namespace NearSplit
open Finset Q1Retention RecordEncode
noncomputable section

def score (L : ℕ) (w : List ℕ) : ℝ :=
  ((2:ℝ)^w.sum)^L / ((3^w.length)^L * 2^w.length)

theorem pos (L : ℕ) (w : List ℕ) : 0 < score L w := by
  unfold score
  positivity

theorem concat (L : ℕ) (u v : List ℕ) :
    score L (u ++ v) = score L u * score L v := by
  unfold score
  rw [List.length_append,List.sum_append,pow_add,pow_add,pow_add,mul_pow,mul_pow]
  ring

theorem low {L : ℕ} {w : List ℕ} :
    score L w ≤ 1 ↔ (2^w.sum)^L ≤ (3^w.length)^L * 2^w.length := by
  unfold score
  rw [div_le_one (by positivity)]
  norm_cast

theorem high {L : ℕ} {w : List ℕ} :
    1 ≤ score L w ↔ (3^w.length)^L * 2^w.length ≤ (2^w.sum)^L := by
  unfold score
  rw [one_le_div (by positivity)]
  norm_cast

theorem split (L b n : ℕ) :
    ∃ t ≤ n, NearGap.decay L (word b t) ∧
      ShellSlope.fast L (word (S^[t] b) (n-t)) := by
  obtain ⟨t,ht,p⟩ := exists_max_image (range (n+1)) (fun j => score L (word b j))
    (nonempty_range_iff.mpr (by omega))
  have a := Nat.le_of_lt_succ (mem_range.mp ht)
  refine ⟨t,a,?_,?_⟩
  · intro j _ hj
    rw [RecordEncode.length] at hj
    have e := RecordEncode.add b (t-j) j
    rw [Nat.sub_add_cancel hj] at e
    have g : score L (word b (t-j)) ≤ score L (word b t) :=
      p (t-j) (mem_range.mpr (by omega))
    rw [e,concat] at g
    have u := high.mp (le_of_mul_le_mul_right (by rw [one_mul];exact g)
      (pos L (word b (t-j))))
    rw [RecordEncode.length] at u
    rw [NearGap.arithmetic,e,List.take_append,RecordEncode.length,Nat.sub_self,List.take_zero,
      List.append_nil,List.take_of_length_le (RecordEncode.length _ _).le]
    exact u
  · intro j hj
    rw [RecordEncode.length] at hj
    have g : score L (word b (t+j)) ≤ score L (word b t) :=
      p (t+j) (mem_range.mpr (by omega))
    rw [RecordEncode.add,concat] at g
    have u := low.mp (le_of_mul_le_mul_right (by rw [one_mul];exact g) (pos L (word b t)))
    rw [RecordEncode.length] at u
    have e := RecordEncode.add (S^[t] b) j (n-t-j)
    rw [Nat.add_sub_of_le hj] at e
    rw [e,List.reverse_append,List.take_append,List.length_reverse,RecordEncode.length,
      Nat.sub_self,List.take_zero,List.append_nil,List.take_of_length_le
        (by rw [List.length_reverse,RecordEncode.length]),List.sum_reverse]
    exact u

#print axioms split
end
end NearSplit
