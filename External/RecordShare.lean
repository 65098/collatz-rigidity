import RecordPoint

/-! Different roots sharing the same cut point and chosen clock
produce distinct inverse words of one common length. -/
namespace RecordShare
open Finset Q1Retention UnitWord RecordEncode UnitBudgetWords CrossScale
noncomputable section

theorem monotone {b j l : ℕ} (a : b%2=1) (e : l ≤ j) : weight b j ≤ weight b l := by
  induction j, e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [show weight b (j+1) = weight b j * w (S^[j] b) by exact prod_range_succ _ _]
    have p : 0 ≤ weight b j := prod_nonneg (fun i _ =>
      (Real.exp_pos _).le.trans (low_one _ (orbitPos b (by omega) i)))
    exact (mul_le_of_le_one_right p (show w (S^[j] b) ≤ 1 from sub_le_self _ (by positivity))).trans ih

theorem slice {A : Finset ℕ} {u n : ℕ}
    (a : ∀ b ∈ A, b%2=1 ∧ S^[n] b = u ∧ slow 0 (word b n)) :
    (∑ b ∈ A, weight b n / b) ≤ RecordBound.C * (1/(u:ℝ)) := by
  let W := fun b => word b n
  have e : ∀ b ∈ A, endpoint u (W b) = b := by
    intro b hb
    obtain ⟨o,p,_⟩ := a b hb
    rw [←p]
    exact (decode_word o n).1
  have d : Set.InjOn W A := by
    intro b hb c hc f
    exact (e b hb).symm.trans ((congrArg (endpoint u) f).trans (e c hc))
  have s : RecordBound.admissible n (A.image W) := by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨o,_,l⟩ := a b hb
    exact ⟨RecordEncode.length b n,positive o n,l⟩
  have k := RecordBound.bound s u
  rw [op,sum_image d] at k
  rw [mul_one_div]
  apply le_trans _ (div_le_div_of_nonneg_right k (by positivity))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro b hb
  obtain ⟨o,p,_⟩ := a b hb
  rw [←p]
  exact actual o n

variable {x : ℕ} {B : Finset ℕ} {i j : ℕ → ℕ}

theorem common (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    {u : ℕ} (e : u ∈ B.image (fun b => z b (j (i b)))) :
    (∑ b ∈ B.filter (fun b => z b (j (i b)) = u), weight b (j (i b)) / b) ≤
      RecordBound.C * (1/(u:ℝ)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp e
  let n := t c (j (i c))
  let A := B.filter (fun b => z b (j (i b)) = z c (j (i c)))
  have q : ∀ b ∈ A, t b (j (i b)) = n := by
    intro b hb
    obtain ⟨m,v⟩ := mem_filter.mp hb
    have w := cut (a b m).2
    rw [v] at w
    obtain ⟨p,g⟩ := unique h w (cut (a c hc).2)
    have y := time b (j (i b))
    have l := time c (j (i c))
    rw [g] at y
    exact Nat.add_right_cancel (y.trans ((congrArg j p).trans l.symm))
  have r : ∀ b ∈ A, b%2=1 ∧ S^[n] b = z c (j (i c)) ∧ slow 0 (word b n) := by
    intro b hb
    rw [←q b hb]
    obtain ⟨m,v⟩ := mem_filter.mp hb
    exact ⟨(a b m).1,v,(pieces _ _).2⟩
  apply le_trans _ (slice r)
  apply sum_le_sum
  intro b hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply monotone (r b hb).1
  rw [←q b hb]
  exact Nat.le.intro (time ..)

theorem share (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b))) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤
      RecordBound.C * ∑ u ∈ B.image (fun b => z b (j (i b))), 1/(u:ℝ) := by
  rw [←sum_fiberwise_of_maps_to (g:=fun b => z b (j (i b)))
    (t:=B.image (fun b => z b (j (i b)))) (fun b hb => mem_image_of_mem _ hb),mul_sum]
  exact sum_le_sum (fun _ e => common h a e)

#print axioms slice
#print axioms common
#print axioms share
end
end RecordShare

