-- Lean 4.30.0-rc2. Arbitrary clock and length selected separately at each gate.
import GuardClockPool
namespace GuardClockRare
open GuardClockPool StripPartition ExitRecord PrimitiveRoots WordCover Classical
noncomputable section
def large (R : ℕ) (d : ℝ) (A : ℕ) := ∃ T L, d≤part R A T L

theorem count : ∃ C : ℝ, 0≤C ∧ ∀ (N R : ℕ) (d : ℝ), 0≤d →
    d*(tally (large R d) N:ℝ) ≤ d*tally (lossAt R) N +
      2*(GuardClockMeter.loss+2+C*((3*N).sqrt+1:ℝ)) := by
  obtain ⟨C,c,w⟩ := joint
  refine ⟨C,c,fun N R d p => ?_⟩
  have v (A : ℕ) : ∃ T L, large R d A → d≤part R A T L := by
    by_cases b : large R d A
    · obtain ⟨t,l,u⟩ := b
      exact ⟨t,l,fun _ => u⟩
    exact ⟨0,0,fun z => (b z).elim⟩
  choose T L v using v
  let S := (Finset.range N).filter (fun A => ¬lossAt R A ∧ large R d A)
  have e : tally (large R d) N ≤ tally (lossAt R) N + S.card := by
    have a := GuardRunPack.split (large R d) (lossAt R) N
    have u : tally (fun A => large R d A ∧ ¬lossAt R A) N = S.card := by
      apply Nat.cast_injective (R:=ℝ)
      rw [GuardArmWalk.asSum]
      unfold S
      rw [← Finset.sum_boole]
      simp [bit,and_comm]
    omega
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) p)
  rw [Nat.cast_add,mul_add]
  apply add_le_add le_rfl
  apply le_trans _ (w S N R (fun i a => (Finset.mem_range.mp (Finset.mem_filter.mp a).1).le)
    (fun i a => (Finset.mem_filter.mp a).2.1) T L)
  rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i a
  exact v i (Finset.mem_filter.mp a).2.2

theorem rare : ∃ C : ℝ, 0≤C ∧ ∀ (j k R : ℕ), 9*k≤j → ∀ d : ℝ, 0≤d →
    d*(tally (large R d) (2^j):ℝ) ≤ d*(R*(22*((19:ℝ)/20)^k*2^j+9*k)) +
      2*(GuardClockMeter.loss+2+C*((3*2^j).sqrt+1:ℝ)) := by
  obtain ⟨C,c,w⟩ := count
  refine ⟨C,c,fun j k R a d p => ?_⟩
  apply (w _ R d p).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ p
  have z : (20:ℝ)^k*tally (lossAt R) (2^j) ≤ R*(22*(19^k*2^j)+20^k*(9*k)) :=
    by exact_mod_cast ExitRecord.cost R j k a
  apply le_of_mul_le_mul_left _ (by positivity : 0<(20:ℝ)^k)
  apply le_trans z
  rw [div_pow];field_simp;exact le_of_eq (by ring)
#print axioms rare
end
end GuardClockRare
