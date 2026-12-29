import UnitBudget

/-! Summability of the explicit sixth-power and geometric block errors. -/
namespace UnitBudgetPrice
open UnitBudget
noncomputable section

def price (C : ℝ) (i : ℕ) :=
  C * ((i:ℝ) + 1) * (1 / (k i:ℝ)^6 + (999/1000:ℝ)^(k i))

theorem repeat32 {f : ℕ → ℝ} (pos : ∀ j, 0 ≤ f j) (h : Summable f) :
    Summable fun i => f (k i) := by
  let g : Fin 32 × ℕ → ℝ := fun x => f x.2
  have b : Summable g :=
    (summable_prod_of_nonneg (f := g) (fun x => pos x.2)).mpr
      ⟨fun _ => h, Summable.of_finite⟩
  let index : ℕ → Fin 32 × ℕ := fun i => (⟨i%32, by omega⟩, k i)
  have inj : Function.Injective index := by
    intro i j e
    have a := congrArg (fun x : Fin 32 × ℕ => x.1.val) e
    have d := congrArg Prod.snd e
    dsimp only [index,k] at a d
    omega
  exact b.comp_injective inj

theorem paid (C : ℝ) : Summable (price C) := by
  let r : ℝ := 999/1000
  have p : 0 < r := by norm_num [r]
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)
  have b := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)
  have d := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos p]; norm_num [r])
  have e := summable_geometric_of_lt_one p.le (show r < 1 by norm_num [r])
  have h : Summable (fun j : ℕ => ((j:ℝ)+1) * (1/(j:ℝ)^6 + r^j)) := by
    apply ((a.add b).add (d.add e)).congr
    intro j
    by_cases z : j = 0
    · simp [z]
    have u : (j:ℝ) ≠ 0 := by exact_mod_cast z
    field_simp
  have s := (repeat32 (fun j => by positivity) h).mul_left 32
  have m : Summable (fun i : ℕ => ((i:ℝ)+1) * (1/(k i:ℝ)^6 + r^(k i))) := by
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ s
    intro i
    have t : (i:ℝ) + 1 ≤ 32 * ((k i:ℝ) + 1) := by
      exact_mod_cast (show i + 1 ≤ 32 * (k i + 1) by unfold k; omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right t (by positivity)
  apply (m.mul_left C).congr
  intro i
  unfold price
  rw [mul_assoc]

#print axioms repeat32
#print axioms paid
end
end UnitBudgetPrice
