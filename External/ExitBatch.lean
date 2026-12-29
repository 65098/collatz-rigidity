-- Lean 4.30.0-rc2. Average over the gate A with depth exactly A.
import ActiveSurvival
import ExitPrune
namespace ExitRecord
open PrimitiveRoots FloorUnion WordCover OddCharge Classical
noncomputable section
def value (P : ℕ → Prop) (h : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2^h), if P (2^h+i) then (2^h+(i:ℝ))⁻¹ else 0
def weight (P : ℕ → Prop) (h n : ℕ) : ℝ := ∑ j ∈ Finset.range n, value P (h+j)
def Piece (L : ℕ → ℕ) (R : ℕ) (P : ℕ → Prop) (A x : ℕ) :=
  P x ∧ ∃ u<R, matchAt (L A) A u x
theorem totalShell {L : ℕ → ℕ} (m : Monotone L) (R N : ℕ) (P : ℕ → Prop) (h : ℕ) :
    (∑ A ∈ Finset.range N, if lossAt R A then 0 else value (Piece L R P A) h) ≤ value P h := by
  unfold value
  have e (A : ℕ) : (if lossAt R A then 0 else
      ∑ i ∈ Finset.range (2^h), if Piece L R P A (2^h+i) then (2^h+(i:ℝ))⁻¹ else 0) =
      ∑ i ∈ Finset.range (2^h), if ¬lossAt R A ∧ Piece L R P A (2^h+i) then (2^h+(i:ℝ))⁻¹ else 0 := by
    by_cases a : lossAt R A <;> simp [a]
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases a : ∃ A ∈ Finset.range N, ¬lossAt R A ∧ Piece L R P A (2^h+i)
  · obtain ⟨A,hA,d,b,c⟩ := a
    rw [Finset.sum_eq_single A]
    · rw [if_pos b, if_pos (show ¬lossAt R A ∧ Piece L R P A (2^h+i) from ⟨d,b,c⟩)]
    · intro B _ u
      apply if_neg
      exact fun t => u (once m (show kept L R B (2^h+i) from ⟨t.1,t.2.2⟩) ⟨d,c⟩)
    · exact fun f => (f hA).elim
  · rw [Finset.sum_eq_zero (fun A w => if_neg (fun u => a ⟨A,w,u⟩))]
    split <;> positivity

theorem total {L : ℕ → ℕ} (m : Monotone L) (R N : ℕ) (P : ℕ → Prop) (h n : ℕ) :
    (∑ A ∈ Finset.range N, if lossAt R A then 0 else weight (Piece L R P A) h n) ≤ weight P h n := by
  have e (A : ℕ) : (if lossAt R A then 0 else weight (Piece L R P A) h n) =
      ∑ j ∈ Finset.range n, if lossAt R A then 0 else value (Piece L R P A) (h+j) := by
    by_cases a : lossAt R A <;> simp [weight,a]
  simp only [e];rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ => totalShell m R N P (h+i))

theorem unitShell (P : ℕ → Prop) (t h : ℕ) (l : t≤h)
    (p : ∀ x, 2^h≤x → P x → SummitResidue.Bad t (x%2^t)) :
    value P h ≤ (tally (SummitResidue.Bad t) (2^t):ℝ)/2^t := by
  let Q (i : ℕ) := SummitResidue.Bad t (i%2^t)
  have a (n : ℕ) :
      (∑ i ∈ Finset.range n, if P (2^h+i) then (2^h+(i:ℝ))⁻¹ else 0) * 2^h ≤ (tally Q n:ℝ) := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul]
      unfold tally;rw [bill,Nat.cast_add]
      apply add_le_add ih
      by_cases e : P (2^h+n)
      · have z := p _ (Nat.le_add_right _ n) e
        have q : Q n := by
          unfold Q
          rw [Nat.add_comm, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ l),Nat.add_zero,
            Nat.mod_mod] at z
          exact z
        simp only [if_pos e,bit,if_pos q,Nat.cast_one]
        rw [inv_mul_le_iff₀ (by positivity),mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · simp [e,bit];split <;> norm_num
  have j := AdjacentSmall.repeatCount (SummitResidue.Bad t) (2^t) (Nat.two_pow_pos _) (2^(h-t))
  rw [← pow_add,Nat.sub_add_cancel l] at j
  have u := a (2^h)
  change value P h * 2^h ≤ (tally Q (2^h):ℝ) at u
  change tally Q (2^h)=_ at j
  rw [j,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at u
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^(h-t))
  rwa [mul_left_comm,← pow_add,Nat.sub_add_cancel l]

theorem collective : ∃ C : ℝ, 0≤C ∧ ∀ {L : ℕ → ℕ}, Monotone L →
    ∀ R N H h n : ℕ, 1≤H → H^2≤h → ∀ P : ℕ → Prop,
    (∀ x, 2^h≤x → P x → SummitResidue.Bad (H^2) (x%2^(H^2))) →
    H * (∑ A ∈ Finset.range N, if lossAt R A then 0 else weight (Piece L R P A) h n) ≤ C*n := by
  obtain ⟨C,u,w⟩ := ActiveWalk.allBad
  refine ⟨C,u,?_⟩
  intro L m R N H h n y l P z
  apply le_trans (mul_le_mul_of_nonneg_left (total m R N P h n) (Nat.cast_nonneg H))
  unfold weight
  rw [Finset.mul_sum]
  have v : (∑ _i ∈ Finset.range n, C) = C*n := by simp [mul_comm]
  rw [← v]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (w H y)
  exact mul_le_mul_of_nonneg_left (unitShell P _ _ (by omega) fun x b =>
    z x (le_trans (Nat.pow_le_pow_right (by decide) (by omega : h≤h+i)) b)) (Nat.cast_nonneg _)
#print axioms totalShell
#print axioms collective
end
end ExitRecord
