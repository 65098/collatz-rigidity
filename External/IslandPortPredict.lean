-- Lean 4.30.0-rc2. Conditional coding after deleting the common prefix.
import IslandPortLocal
namespace IslandPortPredict
open IslandPortSuffix IslandPortLocal IslandPortAverage IslandPortShear
open IslandRestart IslandPortSplit IslandPortLock
noncomputable section

def innovation (x D i j k : ℕ) := tail (x+1) D i k - tail x D i j

theorem identity {x X D i j k J K : ℕ} (s : First D x j) (t : First D (x+1) k)
    (u : First D X J) (v : First D (X+1) K) (q : x%2^i=X%2^i) :
    skew x D j k-skew X D J K = innovation x D i j k-innovation X D i J K := by
  have f : (x+1)%2^i=(X+1)%2^i := Nat.ModEq.add_right 1 q
  have a : min i j=min i J := by have := times q s u;omega
  have b : min i k=min i K := by have := times f t v;omega
  unfold skew innovation tail
  rw [← a,← b,preErr D q (min_le_left i j),preErr D f (min_le_left i k)]
  ring

theorem lock {x X D i m L j k J K : ℕ} (s : First D x j) (t : First D (x+1) k)
    (u : First D X J) (v : First D (X+1) K) (q : x%2^i=X%2^i)
    (a : min j k ≤ i) (b : max j k ≤ i+L) (c : max J K ≤ i+L) (d : m≤max j k)
    (e : |innovation x D i j k-innovation X D i J K|<1/2^L) :
    x%2^m=X%2^m := by
  rw [← identity s t u v q] at e
  have g := lastBits s t u v q a b c e
  have z := Nat.pow_dvd_pow 2 d
  rw [← Nat.mod_mod_of_dvd x z,g,Nat.mod_mod_of_dvd X z]

theorem ledger {x M : ℕ} {T U : ℕ → ℕ} (i : ℕ) (p : Path x M T) (q : Path (x+1) M U) :
    3*(∑ d ∈ Finset.range M, |innovation x d i (T d) (U d)|) ≤
      2*(billOdd x i (T M)+billOdd (x+1) i (U M)) := by
  have h : (∑ d ∈ Finset.range M, |innovation x d i (T d) (U d)|) ≤
      ∑ d ∈ Finset.range M, (tail x d i (T d)+tail (x+1) d i (U d)) := by
    apply Finset.sum_le_sum
    intro d l
    have f := (Finset.mem_range.mp l).le
    unfold innovation
    rw [abs_le];constructor <;> linarith [nonneg i (p d f), nonneg i (q d f)]
  rw [Finset.sum_add_distrib] at h
  linarith [IslandPortSuffix.sum i p,IslandPortSuffix.sum i q,nonneg i (p M le_rfl),nonneg i (q M le_rfl)]
#print axioms lock
#print axioms ledger
end
end IslandPortPredict
