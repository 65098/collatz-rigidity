-- Lean 4.30.0-rc2. Each child residue receives a dense family in one later shell.
import IslandPortGrove
import ForestSparse
namespace IslandPortThin
open IslandPortThick IslandPortReturn GuardSourceGrid GuardSourceTower GateTest Filter Classical
noncomputable section
open IslandPortGrove (nextSet rent rents retain)
def base (h : ℕ) := DepthPool.pool h \ ForestSparse.dense h

theorem seed (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (mass base) := by
  intro a
  apply DepthTree.survives bad
  apply Summable.of_nonneg_of_le (fun h => by unfold mass; positivity) _ (a.add ForestSparse.paid)
  intro h
  have u : DepthPool.pool h ⊆ base h ∪ ForestSparse.dense h := by
    intro x p
    simp [base,p]
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card u).trans (Finset.card_union_le _ _))) (by positivity)

def grove (w M : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => base
  | d+1 => nextSet (grove w M d) w M
theorem sub (w M d h : ℕ) : grove w M d h ⊆ DepthPool.pool h := by
  induction d with
  | zero => exact Finset.sdiff_subset
  | succ d ih => exact (Finset.filter_subset _ _).trans ih
theorem scarce {w M d h x : ℕ} (p : x∈grove w M d h) :
    (h.log2+1)*(ForestPairs.hits h (ForestSparse.span h) x).card < 2^(ForestSparse.span h) := by
  have m : x∈base h := by
    induction d with
    | zero => exact p
    | succ d ih => exact ih (Finset.mem_filter.mp p).1
  by_contra! b
  exact (Finset.mem_sdiff.mp m).2 (Finset.mem_filter.mpr ⟨sub w M d h p,b⟩)
#print axioms scarce
theorem fits (w M d : ℕ) : Fits (grove w M d) := by
  intro h x t
  have p := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub w M d h t)).1).1).1
  rwa [pow_succ']

theorem survives (bad : ∃ x, 0<x ∧ ¬Converges x) (w M d : ℕ) :
    ¬Summable (mass (grove w M d)) := by
  induction d with
  | zero => exact seed bad
  | succ d ih => exact retain (fits w M d) ih w M

theorem often (bad : ∃ x, 0<x ∧ ¬Converges x) (w M d : ℕ) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(grove w M d h).card := by
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2*(grove w M d h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  apply survives bad w M d
  apply Summable.of_norm_bounded_eventually rents
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  unfold mass rent
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast l.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h))

def Family (w M d h x r j : ℕ) (A : Finset ℕ) :=
  h+w+M<j ∧ 2^(j-(h+w)) < A.card*(j-(h+w)+1)^2 ∧
  ∀ y∈A, y∈grove w M d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
    Inherits h x y ∧ OrbitWindows.Boundary y

theorem branch {w M d h x r : ℕ} (t : x∈grove w M (d+1) h) (l : r<2^w) :
    ∃ j A, Family w M d h x r j A := by
  obtain ⟨j,b,e⟩ := (Finset.mem_filter.mp t).2 r l
  let A := fiber (grove w M d) (h+w) (x+2^(h+1)*r) j
  refine ⟨j,A,b,?_,?_⟩
  · change (2:ℝ)^(j-(h+w))*rent (j-(h+w)) < A.card at e
    unfold rent at e
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)] at e
    exact_mod_cast e
  intro y v
  obtain ⟨m,p⟩ := Finset.mem_filter.mp v
  rw [show h+w+1=h+1+w by omega] at p
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub w M d j m)).1).1).2
  refine ⟨m,p,?_,g.1.1.2⟩
  have a : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← p,Nat.mod_add_div]
  exact a ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
#print axioms branch
#print axioms often
end
end IslandPortThin
