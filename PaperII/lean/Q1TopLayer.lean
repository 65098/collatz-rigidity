import Q1TopLine

/-! Select clock 2*n+1−ceil(log₂(3^i)) in the layer n+1−i. -/
namespace Q1Top
open RankAudit RankAudit.Clock Q2Audit Finset
open scoped Classical
noncomputable section

def stamp (n i : ℕ) := (2*n - lag i) + 1

theorem stamp_inj (n : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (eq : stamp n i = stamp n j) : i = j := by
  have ai := lag_small i
  have aj := lag_small j
  unfold stamp at eq
  exact lag_strict.injective (by omega)

variable {Y X b n i K : ℕ}

theorem upperSource (hi : i ≤ n)
    (hx : 2^(2*(n+1))*Y ≤ 3^(n+1)*(X+1)) :
    2^(2*n-lag i+1+1)*Y ≤ 3^(n-i+1)*(X+1) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^i)
  have a : lag i + (2*n-lag i+1+1) = 2*(n+1) := by have := lag_small i;omega
  rw [← mul_assoc (3^i) (3^_), ← pow_add,show i+(n-i+1)=n+1 by omega]
  refine (Nat.mul_le_mul_right _ (lower_pow i)).trans ?_
  rwa [← mul_assoc,← pow_add,a]

theorem roundFloor (n Y : ℕ) (hy : 12 * 3^(n+1) ≤ Y) :
    Y ≤ 8*3^(n+1)*(Y/(4*3^(n+1))) := by
  have v := Nat.lt_mul_div_succ Y (by positivity : 0 < 4*3^(n+1))
  have r : 1 ≤ Y/(4*3^(n+1)) := Nat.div_pos (by omega) (by positivity)
  nlinarith [Nat.mul_le_mul_left (3^(n+1)) r]

theorem payment (hi : i ≤ n) (hn : 0 < n) (hk : 2*(lag i)^2 ≤ n)
    (hy : 12*3^(n-i+1) ≤ Y) :
    n.centralBinom * Y ≤
      32 * 3^(n+1) * (B n (lag i) i * (Y/(4*3^(n-i+1)))) := by
  have j : i ≤ lag i := lag_strict.id_le i
  have a := balanced_half hn hk j
  have f := roundFloor (n-i) Y hy
  have sm := (upper_pow i).le
  have l := Nat.mul_le_mul_right (B n (lag i) i) (Nat.mul_le_mul_left 2 sm)
  refine (Nat.mul_le_mul (a.trans l) f).trans ?_
  rw [show n+1=i+(n-i+1) by omega,pow_add]
  exact le_of_eq (by ring)

theorem layer (h : Regime Y X b n) (hk : 8*K^2 ≤ n) (hb : b+K ≤ n+1)
    (hit : i < K) :
    (n.centralBinom:ℝ) * ((Y:ℝ)/3^(n+1)) ≤
      32 * (∑ _x ∈ lines Y X b (n+1) (stamp n i), (1:ℝ)) := by
  have hi : i ≤ n := by omega
  have grow : 2*(lag i)^2 ≤ n := by
    have z : lag i ≤ 2*K := by have := lag_small i; omega
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left z 2)) (by nlinarith)
  have hy : 12*3^(n-i+1) ≤ Y :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans h.room
  have low := lineLower (d:=n+1) (n:=n-i) (b:=b) (by omega) (by omega)
    hy (upperSource hi h.source)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 32))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have p : (n.centralBinom:ℝ) * Y ≤
      32 * 3^(n+1) * ((B n (lag i) i : ℝ) * ((Y/(4*3^(n-i+1)):ℕ):ℝ)) := by
    exact_mod_cast payment hi (by have := h.depth;omega) grow hy
  apply p.trans
  unfold B
  exact le_of_eq (by ring)

#print axioms stamp_inj
#print axioms payment
#print axioms layer
end
end Q1Top
