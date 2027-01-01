import StripWidths
namespace RightWidth
open ActiveWalk SummitTree StripLaw
theorem quadratic {s : S} (p : 0<s.1) {n k : ℕ} (q : n≤(k+1)^2) :
    1/((k:ℝ)+1) ≤ 2*tree live n s := by
  have l : (1:ℝ)≤level s := by unfold level; exact_mod_cast p
  have u : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast q
  have a : (1:ℝ)≤((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have b : (1:ℝ)≤(level s)^2 := by nlinarith
  have e : Real.sqrt ((level s)^2+3*n) ≤ 2*level s*((k:ℝ)+1) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left a (by positivity : 0≤(level s)^2),
      mul_le_mul_of_nonneg_right b (by positivity : 0≤((k:ℝ)+1)^2)]
  have v := (StripCubic.floorBound n s).trans (mul_le_mul_of_nonneg_right e (nonneg livePos _ _))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by linarith : 0<level s)
  linarith only [v]

theorem cannotSum (s : ℕ → S) (p : ∀ k, 0<(s k).1)
    (n : ℕ → ℕ) (q : ∀ k, n k≤(k+1)^2) : ¬Summable (fun k => tree live (n k) (s k)) := by
  intro hs
  have u : Summable (fun k : ℕ => 1/((k:ℝ)+1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => quadratic (p k) (q k)) (hs.mul_left 2)
  have v : Summable (fun k : ℕ => (1:ℝ)/(k:ℝ)^1) := by
    apply (summable_nat_add_iff 1).mp
    simpa using u
  exact (by decide : ¬1<(1:ℕ)) (Real.summable_one_div_nat_pow.mp v)

theorem prefixes (h x n : ℕ → ℕ) (p : ∀ k, StripWidths.Regular (h k) (x k))
    (q : ∀ k, n k≤(k+1)^2) : ¬Summable (fun k => portion (h k) (x k) (n k)) := by
  choose s f _ _ a using fun k => StripWidths.state (p k)
  have w (k : ℕ) := exactPortion (Finset.mem_range.mp (GuardBloomCost.fitsPool _ (p k).1)) (f k) (n k)
  simp_rw [w]
  exact cannotSum s a n q
#print axioms quadratic
#print axioms cannotSum
#print axioms prefixes
end RightWidth
