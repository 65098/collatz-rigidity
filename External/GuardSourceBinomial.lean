-- Lean 4.30.0-rc2. Arithmetic lifts, followed by the upstream Pascal bound.
import GuardSourceResidue
import Erdos1135.Tao.Renewal.Lemma77PascalGaussian
namespace GuardSourceBinomial
open Clock24 CrossScale Classical Erdos1135.Tao.TaoSection7Lemma77
noncomputable section

def delta (r m n t : ℕ) := odds (r+2^m*t) (m+n)-odds r m

theorem pair (r m n t : ℕ) :
    (delta r m (n+1) t=delta r m n t ∧ delta r m (n+1) (2^n+t)=delta r m n t+1) ∨
    (delta r m (n+1) t=delta r m n t+1 ∧ delta r m (n+1) (2^n+t)=delta r m n t) := by
  let x := r+2^m*t
  have e := DeepFork.shadow x 1 (m+n)
  have u : odds r m≤odds x (m+n) := by
    rw [ChargeLanding.splitOdds,(DeepFork.shadow r t m).1]
    omega
  have v : 3^odds x (m+n)%2=1 := by rw [Nat.pow_mod];simp
  unfold delta
  rw [show r+2^m*(2^n+t)=x+2^(m+n)*1 by unfold x;rw [pow_add];ring,
      ← Nat.add_assoc m n 1,odds,odds.eq_2 _ (m+n),e.1,e.2,mul_one]
  unfold x at *
  omega

theorem exactCount (r m n k : ℕ) :
    (∑ t ∈ Finset.range (2^n), if delta r m n t=k then 1 else 0)=n.choose k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,Finset.sum_range_one];cases k <;> simp [delta]
  | succ n ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    cases k with
    | zero =>
      have z := ih 0;rw [Nat.choose_zero_right] at z
      rw [Nat.choose_zero_right];apply Eq.trans _ z
      apply Finset.sum_congr rfl
      intro t _
      rcases pair r m n t with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
    | succ k =>
      rw [Nat.choose_succ_succ,← ih,← ih,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rcases pair r m n t with ⟨a,b⟩|⟨a,b⟩ <;> (simp [a,b]; try omega)

theorem copies (r m n k q : ℕ) :
    (∑ t ∈ Finset.range (2^(n+q)), if delta r m n t=k then 1 else 0)=2^q*n.choose k := by
  induction q with
  | zero => simpa using exactCount r m n k
  | succ q ih =>
    rw [← Nat.add_assoc,pow_succ,mul_two,Finset.sum_range_add,ih,pow_succ 2 q]
    have u : ∀ t, delta r m n (2^(n+q)+t)=delta r m n t := by
      intro t
      unfold delta
      rw [show r+2^m*(2^(n+q)+t)=r+2^m*t+2^(m+n)*2^q by rw [pow_add,pow_add];ring,
        (DeepFork.shadow _ _ _).1]
    simp_rw [u,ih];ring

theorem fair (n k : ℕ) :
    (n.choose k:ℝ) ≤ (2:ℝ)^n * (((n+1:ℕ):ℝ)^(-(1/2:ℝ))) := by
  have v := lemma77FairBinomialMass_le_rpow n k
  unfold lemma77FairBinomialMass at v
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^n)] at v
  exact v
#print axioms exactCount
#print axioms fair
end
end GuardSourceBinomial
