-- Lean 4.30.0-rc2. Only charge depths at which both real paths align.
import IslandPortShear
namespace IslandPortLedger
open IslandPortShear IslandPortAverage IslandPortPhase IslandRestart CrossScale Clock24

theorem spent {x M : ℕ} {T U : ℕ → ℕ} (p : Path x M T) (q : Path (x+1) M U)
    {S : Finset ℕ} (s : S ⊆ Finset.range M) :
    (∑ d ∈ S, weight x d (T d) (U d)) ≤ 2*T M+2*U M := by
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg s (fun d _ _ =>
    show 0≤weight x d (T d) (U d) from add_nonneg (pos _ _ _) (pos _ _ _)))
  unfold weight
  rw [Finset.sum_add_distrib]
  linarith [IslandPortAverage.sum p,IslandPortAverage.sum q,pos x M (T M),pos (x+1) M (U M)]

theorem ledger {x X M : ℕ} {T U V W : ℕ → ℕ}
    (p : Path x M T) (q : Path (x+1) M U) (r : Path X M V) (u : Path (X+1) M W)
    {S : Finset ℕ} (s : S ⊆ Finset.range M)
    (a : ∀ d∈S, T d=V d) (b : ∀ d∈S, U d=W d)
    (l : ∀ d∈S, (run (X+1) (U d):ℝ)-run (x+1) (U d) =
      factor d x (T d) (U d)*((run X (T d):ℝ)-run x (T d))) :
    (∑ d ∈ S, (|((run X (T d):ℝ)-run x (T d))/scale d x (T d)-((X:ℝ)-x)/2^d|+
      |skew x d (T d) (U d)|)) ≤ (T M:ℝ)+U M+V M+W M := by
  have c := spent p q s
  have f := spent r u s
  have k : 2*(∑ d ∈ S, (|((run X (T d):ℝ)-run x (T d))/scale d x (T d)-((X:ℝ)-x)/2^d|+
      |skew x d (T d) (U d)|)) ≤
      (∑ d ∈ S, weight x d (T d) (U d))+(∑ d ∈ S, weight X d (V d) (W d)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d g
    have m := (Finset.mem_range.mp (s g)).le
    have A := r d m
    have B := u d m
    rw [← a d g] at A
    rw [← b d g] at B
    rw [mul_add,← a d g,← b d g]
    have e := IslandRestart.same (p d m) A
    exact toll e (sync e (IslandRestart.same (q d m) B) (l d g))
  linarith
#print axioms ledger
end IslandPortLedger
