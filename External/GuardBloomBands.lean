-- Lean 4.30.0-rc2. Explicit disjoint height blocks, independent of the unknown bad orbit.
import GuardBloomTower
namespace GuardBloomBands
open GuardBloomWindow GuardBloomTower GuardBloomCost GuardBloomRate Filter GateTest
noncomputable section

def bill (k : ℕ) := (k+1)*(k+1)*2^k
def span (k : ℕ) := (k+1)*(bill k+1)
def index : ℕ → ℕ
  | 0 => 0
  | k+1 => index k+span k
def edge (k : ℕ) := atRank (index k)
def width (h : ℕ) := Nat.findGreatest (fun k => edge k ≤ h) h

theorem inc : StrictMono index := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [index];unfold span;exact Nat.lt_add_of_pos_right (by positivity)
theorem grow : StrictMono edge := fun _ _ l => Nat.succ_lt_succ (rankMono (inc l))
theorem atBand {k h : ℕ} (p : edge k≤h) (b : h<edge (k+1)) : width h=k := by
  have q := grow.id_le k
  have a := Nat.findGreatest_spec (P:=fun i => edge i≤h) (q.trans p) p
  apply Nat.le_antisymm _ (Nat.le_findGreatest (q.trans p) p)
  by_contra! l
  exact b.not_ge ((grow.monotone (show k+1≤width h from l)).trans a)
theorem diverges : Tendsto width atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (edge k)] with h p
  exact Nat.le_findGreatest ((grow.id_le k).trans p) p

theorem surplus (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, M (edge k)+reserve+cost k (k+1)<M (edge (k+1)) := by
  obtain ⟨ε,p,g⟩ := increments bad
  obtain ⟨N,t⟩ := eventually_atTop.mp g
  obtain ⟨J,z⟩ := exists_nat_gt ((|bound+2*reserve|+3)/ε)
  rw [div_lt_iff₀ p] at z
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop J] with k a b
  have v := t (index k) (a.trans (inc.id_le k)) (span k)
  have f : |bound+2*reserve|+3 < ε*((k:ℝ)+1) := by
    have l : (J:ℝ)≤k := by exact_mod_cast b
    nlinarith
  have e : (bill k:ℝ)=cost k (k+1) := by unfold cost bill;push_cast;rfl
  have r := mul_lt_mul_of_pos_right f (by positivity : (0:ℝ)<(bill k:ℝ)+1)
  have d : (span k:ℝ)=((k:ℝ)+1)*((bill k:ℝ)+1) := by simp [span]
  unfold edge;rw [index]
  rw [d] at v
  rw [← e]
  nlinarith only [v,r,le_abs_self (bound+2*reserve),Nat.cast_nonneg (α:=ℝ) (bill k),
    mul_nonneg (abs_nonneg (bound+2*reserve)) (Nat.cast_nonneg (α:=ℝ) (bill k))]

theorem every (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ width h=k ∧
      Dense h (edge (k+1)) k (k+1) := by
  filter_upwards [surplus bad] with k a
  obtain ⟨h,p,b,m⟩ := GuardBloomWindow.select a
  exact ⟨h,p,b,atBand p b,m⟩
#print axioms diverges
#print axioms every
end
end GuardBloomBands
