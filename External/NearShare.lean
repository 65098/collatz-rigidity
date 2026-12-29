import NearSplit
import ShellSlopeCount
import RecordShare

/-! Each cut is charged once even when clocks vary by first entrance. -/
namespace NearShare
open Finset CrossScale Q1Retention RecordEncode
open RecordShare (enters)
noncomputable section

def t (L b n : ℕ) := Classical.choose (NearSplit.split L b n)
def r (L b n : ℕ) := n - t L b n
def z (L b n : ℕ) := S^[t L b n] b

theorem time (L b n : ℕ) : t L b n + r L b n = n :=
  Nat.add_sub_of_le (Classical.choose_spec (NearSplit.split L b n)).1

theorem cut {x b i n : ℕ} (L : ℕ) (a : enters x b i n) :
    enters x (z L b n) i (r L b n) := by
  have e := time L b n
  constructor
  · rw [z,← Function.iterate_add_apply,Nat.add_comm,time]
    exact a.1
  intro k hk j
  rw [z,← Function.iterate_add_apply]
  exact a.2 _ (by omega) j

theorem candidate {x b i n : ℕ} (L : ℕ) (o : b%2=1) (a : enters x b i n) :
    ShellSlope.candidate L x (z L b n) :=
  ⟨PeriodSpine.oddIter (by omega) o _,r L b n,i,
    (Classical.choose_spec (NearSplit.split L b n)).2.2,(cut L a).1⟩

variable {x L : ℕ} {B : Finset ℕ} {i j : ℕ → ℕ}

theorem common (l : 0<L) (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    {u : ℕ} (e : u ∈ B.image (fun b => z L b (j (i b)))) :
    (∑ b ∈ B.filter (fun b => z L b (j (i b)) = u), weight b (j (i b)) / b) ≤
      4 * NearMix.C * (L:ℝ)^3 * (1/(u:ℝ)) := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp e
  let n := t L c (j (i c))
  let A := B.filter (fun b => z L b (j (i b)) = z L c (j (i c)))
  have q : ∀ b ∈ A, t L b (j (i b)) = n := by
    intro b hb
    obtain ⟨m,v⟩ := mem_filter.mp hb
    have w := cut L (a b m).2
    rw [v] at w
    obtain ⟨p,g⟩ := RecordShare.unique h w (cut L (a c hc).2)
    have y := time L b (j (i b))
    have l := time L c (j (i c))
    rw [g] at y
    exact Nat.add_right_cancel (y.trans ((congrArg j p).trans l.symm))
  have r : ∀ b ∈ A, b%2=1 ∧ S^[n] b = z L c (j (i c)) ∧ NearGap.decay L (word b n) := by
    intro b hb
    rw [←q b hb]
    obtain ⟨m,v⟩ := mem_filter.mp hb
    exact ⟨(a b m).1,v,(Classical.choose_spec (NearSplit.split L b (j (i b)))).2.1⟩
  rw [mul_one_div]
  apply le_trans _ (NearGap.actual l r)
  apply sum_le_sum
  intro b hb
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply RecordShare.monotone (r b hb).1
  rw [←q b hb]
  exact Nat.le.intro (time ..)

theorem share (l : 0<L) (h : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b))) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤
      4 * NearMix.C * (L:ℝ)^3 * ∑ u ∈ B.image (fun b => z L b (j (i b))), 1/(u:ℝ) := by
  rw [←sum_fiberwise_of_maps_to (g:=fun b => z L b (j (i b)))
    (t:=B.image (fun b => z L b (j (i b)))) (fun b hb => mem_image_of_mem _ hb),mul_sum]
  exact sum_le_sum (fun _ e => common l h a e)

#print axioms candidate
#print axioms share
end
end NearShare
