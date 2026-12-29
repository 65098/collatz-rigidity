-- Lean 4.30.0-rc2. True boundaries after trimming every short odd suffix at once.
import IslandPortLowWork
namespace IslandPortLowShare
open IslandPortLowWork IslandLadderMass GuardRunStack OrbitWindows GateTest
open CrossScale Clock24 ForestLiveRate ForestTurnShare GuardSourceTower Filter Finset Classical
noncomputable section
def Long (h y : ℕ) := ∀ t≤2*h+1, ∀ n, run (run y t) n≤2^(h/10) → h<odds (run y t) n
def edge (h : ℕ) := (range (2*2^h)).filter fun y => 2^h≤y ∧ Boundary y
def kept (h : ℕ) := (edge h).filter (Long h)
def ratio (h : ℕ) := ((kept h).card:ℝ)/(livePool h).card
theorem eq (h : ℕ) : ((edge h).card:ℝ)=OrbitPower.shell (2^h) :=
  by unfold OrbitPower.shell;rw [StripLaw.count];congr 2;ext x;simp [edge]
theorem upper (h : ℕ) : ratio h ≤ share h := by
  unfold ratio share
  rw [← eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
theorem error {h : ℕ} (l : 2^24≤h) :
    share h/(1+(h.sqrt:ℝ)) ≤ ratio h/(1+(h.sqrt:ℝ))+4*rate exceptional h := by
  let U := (range (2*2^h)).filter (exceptional h)
  have sub : edge h ⊆ kept h ∪ U := by
    intro x a
    by_cases b : exceptional h x
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨a,fun _ v _ g => far l (mem_filter.mp a).2.1 b v g⟩)
  have c : ((edge h).card:ℝ) ≤ (kept h).card+(U.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have w := ForestLiveFloor.bound h
  unfold mass at w
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,pow_succ] at w
  have v : (2:ℝ)^h ≤ 4*((livePool h).card*(1+(h.sqrt:ℝ))) := by linarith
  have p : 0 < ((livePool h).card:ℝ)*(1+(h.sqrt:ℝ)) := by linarith [pow_pos (by norm_num : (0:ℝ)<2) h]
  unfold share ratio rate
  rw [← eq,StripLaw.count,div_div,div_div]
  apply (div_le_div_of_nonneg_right c p.le).trans
  rw [add_div]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_div_iff₀ p (by positivity)]
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg U.card)).trans_eq (by unfold U;ring)
theorem criterion : (∀ x, 0<x → Converges x) ↔
    Summable (fun h : ℕ => ratio h / (1+(h.sqrt:ℝ))) := by
  rw [ForestTurnShare.criterion]
  constructor
  · intro a
    exact Summable.of_nonneg_of_le (fun _ => by unfold ratio;positivity)
      (fun h => div_le_div_of_nonneg_right (upper h) (by positivity)) a
  intro a
  apply Summable.of_norm_bounded_eventually (a.add (IslandLadderMass.paid.mul_left 4))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2^24)] with h b
  rw [Real.norm_of_nonneg (by unfold share;positivity)]
  exact error b
#print axioms criterion
end
end IslandPortLowShare
