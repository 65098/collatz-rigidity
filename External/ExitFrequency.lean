import ExitStrip
namespace ExitRecord
open PrimitiveRoots OddCharge WordCover Classical
noncomputable section

def terms (L : ℕ → ℕ) (R r h n A : ℕ) := weight (Piece L R (screen r) A) h n

theorem termsPos (L : ℕ → ℕ) (R r h n A : ℕ) : 0≤terms L R r h n A := by
  unfold terms weight value
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem countLarge (P : ℕ → Prop) (f : ℕ → ℝ) (N : ℕ) (d : ℝ) (dp : 0≤d)
    (l : ∀ i, 0≤f i) :
    d*(tally (fun i => d≤f i) N:ℝ) ≤ d*tally P N+
      ∑ i ∈ Finset.range N, if P i then 0 else f i := by
  unfold tally
  induction N with
  | zero => simp [bill]
  | succ N ih =>
    simp only [bill, Nat.cast_add,mul_add,Finset.sum_range_succ]
    have b : d*(bit (d≤f N):ℝ) ≤ d*(bit (P N):ℝ)+(if P N then 0 else f N) := by
      by_cases u : P N <;> by_cases w : d≤f N <;> simp [bit,u,w] <;> linarith [l N]
    linarith

theorem batch : ∃ C : ℝ, 0≤C ∧ ∀ {L : ℕ → ℕ}, Monotone L →
    ∀ R j k H r h n : ℕ, 9*k≤j → 1≤H → 1≤r → H^2+r≤h → ∀ d : ℝ, 0≤d →
    d*(tally (fun A => d≤terms L R r h n A) (2^j):ℝ) ≤
      d*R*(22*((19:ℝ)/20)^k*2^j+9*k) + C*n/H := by
  obtain ⟨C,cp,q⟩ := pooled
  refine ⟨C,cp,?_⟩
  intro L m R j k H r h n a b e y d dp
  apply le_trans (countLarge (lossAt R) _ _ d dp (termsPos L R r h n))
  apply add_le_add
  · have z : (20:ℝ)^k*tally (lossAt R) (2^j) ≤ R*(22*(19^k*2^j)+20^k*(9*k)) :=
      by exact_mod_cast cost R j k a
    rw [mul_assoc d]
    apply mul_le_mul_of_nonneg_left _ dp
    apply le_of_mul_le_mul_left _ (by positivity : 0<(20:ℝ)^k)
    apply le_trans z
    rw [div_pow];field_simp;exact le_of_eq (by ring)
  · rw [le_div_iff₀ (show 0<(H:ℝ) by exact_mod_cast b),mul_comm]
    exact q m R _ H r h n b e y
#print axioms batch
end
end ExitRecord
