import ActiveSurvival

/-!
Uniform square-root survival bound on all relative states.
The inputs are the occupation and supermartingale estimates from ActiveWalk.
No assumption on synchronization probabilities.
-/
noncomputable section
namespace Q1Sync
open ActiveWalk

theorem height_nonneg (D : Budget) (s : S) : 0 ≤ height D s := by
  exact add_nonneg (Nat.cast_nonneg _) (D.free _)

/-- Trade the occupation bound below H against the cost of a height above H. -/
theorem survive_any (D : Budget) (s : S) (n H : ℕ) (h : 1 ≤ H) (k : H^2 ≤ n) :
    (H:ℝ) * tree live n s ≤ 29 * height D s := by
  let g (u : S) := (H:ℝ)*Sharp.charge D H u
  have g0 (u) : 0 ≤ g u :=
    mul_nonneg (Nat.cast_nonneg _) (Sharp.fee D H u).1
  have pay (u) : (H:ℝ)*live u ≤ g u - mean g u + height D u := by
    have v := mul_le_mul_of_nonneg_left (Sharp.fee D H u).2 (Nat.cast_nonneg (α:=ℝ) H)
    unfold mean at *
    unfold g height
    linarith [raw H u,D.free u]
  have z := trade (Nat.cast_nonneg _) g0 liveFalls (stable D) pay n s
  have eh : 1 ≤ (H:ℝ) := by exact_mod_cast h
  have ek : (H:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast k
  have en : 0 < (n:ℝ) := by nlinarith
  have cost : Sharp.cost H ≤ 28*(H:ℝ) := by
    have w := (Sharp.capCost H).2
    unfold width at w
    linarith
  have m : D.V s + (min s.1 H : ℕ) ≤ height D s := by
    have w : ((min s.1 H : ℕ) : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast min_le_left s.1 H
    unfold height level
    linarith
  have cap : Sharp.charge D H s ≤ 28*(H:ℝ)*height D s :=
    (Sharp.capCharge D H s).trans (mul_le_mul cost m
      (add_nonneg (D.free _) (Nat.cast_nonneg _)) (by positivity))
  have v := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) H)
  have w := mul_le_mul_of_nonneg_right ek (height_nonneg D s)
  apply le_of_mul_le_mul_left _ en
  unfold g at z
  linarith only [z,v,w]

theorem survive_sqrt (D : Budget) (s : S) (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt ((n:ℝ) + 1) * tree live n s ≤ 58 * height D s := by
  let H := Nat.sqrt n
  have h : 1 ≤ H := Nat.le_sqrt.mpr hn
  have sq : H^2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have a : Real.sqrt ((n:ℝ)+1) ≤ 2*(H:ℝ) := by
    have u : n+1 ≤ (H+1)^2 := Nat.lt_succ_sqrt' n
    have v : (n:ℝ)+1 ≤ ((H:ℝ)+1)^2 := by exact_mod_cast u
    have e : 1 ≤ (H:ℝ) := by exact_mod_cast h
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,v.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
    linarith
  have z := mul_le_mul_of_nonneg_right a (nonneg livePos n s)
  linarith only [z,survive_any D s n H h sq]

theorem cap_state (D : Budget) (j : ℕ) (c : ℤ) :
    height D (j,c) ≤ j + amp c + D.B := by
  have w : live (j,c) ≤ 1 := by unfold live; split <;> norm_num
  have e : psi (j,c) ≤ amp c := by
    have h : (0.57:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_left (by unfold amp; positivity) h
  have t := D.capOne (j,c)
  have b := mul_le_mul_of_nonneg_left w (show 0 ≤ D.B by linarith [D.pos])
  change (j:ℝ) + D.V (j,c) ≤ _
  linarith only [t,b,e]

#print axioms survive_any
#print axioms survive_sqrt
#print axioms cap_state
end Q1Sync
