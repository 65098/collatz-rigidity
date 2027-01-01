import Q1SyncPower

/-! No targetwise randomness.  The only low-bit input to division is the
    frequency of endpoints in the odd order. -/
noncomputable section
namespace Q1Sync
open RankAudit RankAudit.Clock Filter Topology Finset

def earlyCost (w : Window) (t : ℕ) :=
  w.cost fun y => (early (w.rows y) y t).card
def topCost (w : Window) (d : ℕ) :=
  w.cost fun y => (top (w.rows y) y d).card
def upperCost (w : Window) (d h : ℕ) :=
  w.cost fun y => (over (w.rows y) y d h).card
def missCost (w : Window) (h : ℕ) :=
  w.cost fun y => (missing (w.rows y) h).card
def price (t h : ℕ) : ℝ := 2 * proportion (t+1) (badPow (t+1) h) / (3:ℝ)^h

theorem scale (w : Window) (a : ℝ) (f : ℕ → ℝ) :
    (w.cost fun i => a * f i) = a * w.cost f := by
  simp only [Window.cost,← mul_sum,mul_div_assoc]

theorem on_shell (Y X b d h t : ℕ) :
    let w := shell Y X b d
    missCost w h ≤ earlyCost w (t+1) + upperCost w d h +
      (price t h + factor t h * w.breakCost) := by
  intro w
  have row (y : ℕ) (hy : y ∈ w.targets) :
      ((missing (w.rows y) h).card : ℝ) ≤
        (early (w.rows y) y (t+1)).card + ((over (w.rows y) y d h).card:ℝ) +
        (price t h * w.n y + factor t h * (breaks (w.rows y)).card) :=
    on_tree y X b d h t (shell_odd hy)
  have a := Window.cost_mono row
  rw [Window.cost_add,Window.cost_add,Window.cost_add,scale,scale] at a
  have z : w.cost w.n ≤ 1 := div_self_le_one w.mass
  have c : 0 ≤ price t h := by unfold price proportion; positivity
  exact a.trans (add_le_add le_rfl (add_le_add (mul_le_of_le_one_right c z) le_rfl))

theorem price_zero (h : ℕ) : Tendsto (fun t => price t h) atTop (𝓝 0) := by
  have a := (badPow_limit h).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def,price,proportion] using (a.const_mul (2:ℝ)).div_const ((3:ℝ)^h)

variable (Y X b d : ℕ → ℕ)
local notation "W" => (fun i => shell (Y i) (X i) (b i) (d i))

theorem missing_zero (h : ℕ)
    (early_small : ∀ l, Tendsto (fun i => earlyCost (W i) l) atTop (𝓝 0))
    (high_small : Tendsto (fun i => upperCost (W i) (d i) h) atTop (𝓝 0))
    (j_small : Tendsto (fun i => (W i).breakCost) atTop (𝓝 0)) :
    Tendsto (fun i => missCost (W i) h) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => lt_of_lt_of_le ha
      (Window.cost_nonneg (fun _ _ => Nat.cast_nonneg _))
  intro a ha
  obtain ⟨t,ht⟩ := ((price_zero h).eventually_lt_const ha).exists
  have z := ((early_small (t+1)).add high_small).add
    ((j_small.const_mul (factor t h)).const_add (price t h))
  simp only [mul_zero,zero_add,add_zero] at z
  exact (z.eventually_lt_const ht).mono fun i hi =>
    lt_of_le_of_lt (on_shell (Y i) (X i) (b i) (d i) h t) hi

theorem holes_zero
    (early_small : ∀ l, Tendsto (fun i => earlyCost (W i) l) atTop (𝓝 0))
    (top_small : Tendsto (fun i => topCost (W i) (d i)) atTop (𝓝 0))
    (j_small : Tendsto (fun i => (W i).breakCost) atTop (𝓝 0)) :
    Tendsto (fun i => (W i).holeCost) atTop (𝓝 0) := by
  have k : Tendsto (fun i => upperCost (W i) (d i) 1) atTop (𝓝 0) := by
    simpa only [upperCost,over_one,topCost] using top_small
  simpa only [missCost,missing_one,Window.holeCost] using
    missing_zero Y X b d 1 early_small k j_small

#print axioms on_shell
#print axioms price_zero
#print axioms missing_zero
#print axioms holes_zero
end Q1Sync
