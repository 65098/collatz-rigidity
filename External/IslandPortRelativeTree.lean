-- Lean 4.30.0-rc2. Scale selectable at each parent length.
import IslandPortRelative
namespace IslandPortRelativeTree
open IslandPortRelative IslandPortKernel
open IslandPortThin (seed base)
open IslandPortThick (Fits)
open IslandPortGrove (rent rents)
open IslandPortReturn GuardSourceGrid GuardSourceTower GateTest Filter Classical
noncomputable section
variable (R : ℕ → ℕ)
def grove (w M : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => base
  | d+1 => nextSet (kernel R) (grove w M d) w M
theorem sub (w M d h : ℕ) : grove R w M d h ⊆ DepthPool.pool h := by
  induction d with
  | zero => exact Finset.sdiff_subset
  | succ d ih => exact (Finset.filter_subset _ _).trans ih
theorem scarce {w M d h x : ℕ} (p : x∈grove R w M d h) :
    (h.log2+1)*(ForestPairs.hits h (ForestSparse.span h) x).card < 2^(ForestSparse.span h) := by
  have m : x∈base h := by
    induction d with
    | zero => exact p
    | succ d ih => exact ih (Finset.mem_filter.mp p).1
  by_contra! b
  exact (Finset.mem_sdiff.mp m).2 (Finset.mem_filter.mpr ⟨sub R w M d h p,b⟩)
#print axioms scarce
theorem fits (w M d : ℕ) : Fits (grove R w M d) := by
  intro h x t
  have p := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub R w M d h t)).1).1).1
  rwa [pow_succ']

theorem survives (bad : ∃ x, 0<x ∧ ¬Converges x) (w M d : ℕ) :
    ¬Summable (mass (grove R w M d)) := by
  induction d with
  | zero => exact seed bad
  | succ d ih => exact retain (valid R) (fits R w M d) ih w M

theorem often (bad : ∃ x, 0<x ∧ ¬Converges x) (w M d : ℕ) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(grove R w M d h).card := by
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2*(grove R w M d h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  apply survives R bad w M d
  apply Summable.of_norm_bounded_eventually rents
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  unfold mass rent
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast l.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h))

def Family (w M d h x r j : ℕ) (A : Finset ℕ) :=
  h+w+M<j ∧ (2:ℝ)^(j-(h+w))*kernel R (h+w) (j-h) < A.card ∧
  ∀ y∈A, y∈grove R w M d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
    Inherits h x y ∧ OrbitWindows.Boundary y

theorem branch {w M d h x r : ℕ} (t : x∈grove R w M (d+1) h) (l : r<2^w) :
    ∃ j A, Family R w M d h x r j A := by
  obtain ⟨j,b,e⟩ := (Finset.mem_filter.mp t).2 r l
  let A := fiber (grove R w M d) (h+w) (x+2^(h+1)*r) j
  refine ⟨j,A,b,?_,?_⟩
  · exact e
  intro y v
  obtain ⟨m,p⟩ := Finset.mem_filter.mp v
  rw [show h+w+1=h+1+w by omega] at p
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub R w M d j m)).1).1).2
  refine ⟨m,p,?_,g.1.1.2⟩
  have a : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← p,Nat.mod_add_div]
  exact a ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
#print axioms branch
#print axioms often
end
end IslandPortRelativeTree
