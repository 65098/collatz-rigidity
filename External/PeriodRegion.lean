import PeriodTransfer
import PeriodTail

/-! Conditional reduction to the lower representatives using a depth-uniform
weak tail constant. The conclusion concerns sparse mass, not all-site energy. -/
namespace PeriodRegion
open Finset Filter PeriodMoment PeriodTransfer
noncomputable section

def low (n : ℕ) := (period n).filter fun y => y < Nat.sqrt (3^n) + 1

def narrow (n : ℕ) (e : ℝ) : Prop :=
  ∀ A ⊆ low n, A.card ≤ n → (∑ y ∈ A, v n y) < e * n

theorem high_mass {C : ℝ} {n : ℕ} (p : 0<C) (h : weak n C)
    {A : Finset ℕ} (s : A ⊆ period n) (k : A.card ≤ n) :
    ((∑ y ∈ A \ low n, v n y) / (n:ℝ))^2 ≤ 16*C/n := by
  apply high p h (sdiff_subset.trans s) (Y := Nat.sqrt (3^n) + 1) _ _
    ((card_le_card sdiff_subset).trans k)
  · intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun t => b (mem_filter.mpr ⟨s a,t⟩))
  · simpa only [pow_two] using (Nat.lt_succ_sqrt (3^n)).le

theorem reduce {C : ℝ} {d : ℕ → ℕ} (p : 0<C) (g : Tendsto d atTop atTop)
    (h : ∀ᶠ i in atTop, weak (d i) C) :
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodTail.small (d i) e) ↔
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, narrow (d i) e) := by
  constructor
  · intro u e q
    filter_upwards [u e q] with i a
    exact fun _ b k => a _ (b.trans (filter_subset _ _)) k
  intro u e q
  have t : Tendsto (fun i => (d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g
  have z := (tendsto_const_nhds (x := 16*C)).div_atTop t
  filter_upwards [h, u (e/2) (half_pos q), z.eventually_lt_const (pow_pos (half_pos q) 2),
    g.eventually (eventually_gt_atTop 0)] with i a b c r
  intro A s k
  have v1 := high_mass p a s k
  have v2 := abs_lt_of_sq_lt_sq (v1.trans_lt c) (half_pos q).le
  have v3 := (div_lt_iff₀ (show (0:ℝ) < d i by exact_mod_cast r)).mp (abs_lt.mp v2).2
  have v4 := b (A ∩ low (d i)) inter_subset_right ((card_le_card inter_subset_left).trans k)
  have j := sum_sdiff (f := v (d i)) (show A ∩ low (d i) ⊆ A from inter_subset_left)
  rw [show A \ (A ∩ low (d i)) = A \ low (d i) by ext; simp] at j
  linarith only [v3,v4,j]

#print axioms high_mass
#print axioms reduce
end
end PeriodRegion
