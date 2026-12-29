-- Lean 4.30.0-rc2. Uniform bill for all prefixes too close for the terminal collision estimate.
import StripCousinPool
import ForestTwinHarmonic
namespace StripHarmonic
open GuardRatioHarmonic StripStopping GuardSourceTower Classical
noncomputable section

def far (j k : ℕ) := 96≤j-k ∧ j≤(j-k)^8
def short (j : ℕ) := (Finset.range j).filter (fun k => ¬far j k)
def prior (S : ℕ → Finset ℕ) (j y : ℕ) :=
  (Finset.range j).filter fun k => far j k ∧ y%2^(k+1)∈S k
def old (S : ℕ → Finset ℕ) (j y : ℕ) :=
  ∑ k∈prior S j y, 1/fee k (y%2^(k+1))
def large (S : ℕ → Finset ℕ) := ∀ i, ∀ x∈S i, i < (StripWidths.gap i x+1)^5

theorem close {S : ℕ → Finset ℕ} (p : large S) (j y : ℕ) :
    ∑ k∈short j, tick S k (y%2^(k+1)) ≤ 96 := by
  by_cases z : (short j).Nonempty
  · let m := (short j).min' z
    let d := j-m
    have t := Finset.mem_filter.mp ((short j).min'_mem z)
    have a := Finset.mem_range.mp t.1
    have u : short j ⊆ Finset.Ico m j :=
      fun _ e => Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ e,Finset.mem_range.mp (Finset.mem_filter.mp e).1⟩
    have c : (short j).card≤d := by simpa [d] using Finset.card_le_card u
    by_cases l : d<96
    · apply (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun k _ => ?_)).trans
      · rw [nsmul_eq_mul,mul_one];exact_mod_cast c.trans l.le
      unfold tick fee;split
      · rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) (StripWidths.gap k (y%2^(k+1)))]
      norm_num
    have o : d^8<j := lt_of_not_ge fun b => t.2 ⟨le_of_not_gt l,b⟩
    have h : 2*d^5≤d^8 := by
      rw [show 8=3+5 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 2≤96^3).trans (Nat.pow_le_pow_left (by omega) _))
    have f : d≤d^5 := by
      simpa using Nat.pow_le_pow_right (show 0<d by omega) (show 1≤5 by decide)
    have pos : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    apply (Finset.sum_le_card_nsmul _ _ (1/(d:ℝ)) (fun k e => ?_)).trans
    · rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ pos]
      have b : ((short j).card:ℝ)≤d := by exact_mod_cast c
      linarith
    unfold tick;split
    next w =>
      have r : m≤k := Finset.min'_le _ _ e
      have b : d^5≤k := by unfold d at *;omega
      have g := b.trans_lt (p _ _ w)
      have i : d≤StripWidths.gap k (y%2^(k+1))+1 :=
        le_of_not_gt fun n => g.not_ge (Nat.pow_le_pow_left n.le 5)
      apply one_div_le_one_div_of_le pos
      unfold fee;rw [add_comm];exact_mod_cast i
    positivity
  simp [Finset.not_nonempty_iff_eq_empty.mp z]

theorem compare {S : ℕ → Finset ℕ} (p : large S) (j y : ℕ) :
    elapsed S j y ≤ old S j y + 96 := by
  unfold elapsed
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => far j k)]
  apply add_le_add _ (close p j y)
  unfold old prior
  conv_rhs => rw [← Finset.filter_filter,Finset.sum_filter]
  exact le_rfl

theorem paid {S : ℕ → Finset ℕ} (p : large S) (u : GuardBloomCost.Fits S) (R : ℝ) :
    Summable (mass (fun j => (S j).filter fun y => old S j y≤R)) := by
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    (GuardRatioHarmonic.paid S (R+96) u)
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y e
  obtain ⟨m,v⟩ := Finset.mem_filter.mp e
  exact Finset.mem_filter.mpr ⟨m,(compare p j y).trans (add_le_add v le_rfl)⟩
#print axioms close
#print axioms paid
end
end StripHarmonic
