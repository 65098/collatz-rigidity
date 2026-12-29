-- Lean 4.30.0-rc2. Each child residue receives a dense family in one later shell.
import IslandPortThick
namespace IslandPortGrove
open IslandPortThick IslandPortReturn GuardSourceGrid GuardSourceTower GateTest Filter Classical
noncomputable section
def rent (k : ℕ) := 1/((k:ℝ)+1)^2
theorem rents : Summable rent := by
  unfold rent
  simpa [rent] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))

def nextSet (S : ℕ → Finset ℕ) (w M h : ℕ) :=
  (S h).filter fun x => ∀ r<2^w, Extend S rent w r M h x

theorem retain {S : ℕ → Finset ℕ} (u : Fits S)
    (n : ¬Summable (mass S)) (w M : ℕ) : ¬Summable (mass (nextSet S w M)) := by
  intro s
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (poor S rent w r M) h :=
    summable_sum fun r a => IslandPortThick.paid u (Finset.mem_range.mp a) rents M
  apply n
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (s.add z)
  intro h
  have sub : S h ⊆ nextSet S w M h ∪ (Finset.range (2^w)).biUnion (fun r => poor S rent w r M h) := by
    intro x m
    apply Finset.mem_union.mpr
    by_cases a : ∀ r<2^w, Extend S rent w r M h x
    · exact .inl (Finset.mem_filter.mpr ⟨m,a⟩)
    push Not at a
    obtain ⟨r,l,g⟩ := a
    exact .inr (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨m,g⟩⟩)
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))) (by positivity)

def grove (w M : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => DepthPool.pool
  | d+1 => nextSet (grove w M d) w M
theorem sub (w M d h : ℕ) : grove w M d h ⊆ DepthPool.pool h := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (Finset.filter_subset _ _).trans ih
theorem fits (w M d : ℕ) : Fits (grove w M d) := by
  intro h x t
  have p := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (sub w M d h t)).1).1).1
  rwa [pow_succ']

theorem survives (bad : ∃ x, 0<x ∧ ¬Converges x) (w M d : ℕ) :
    ¬Summable (mass (grove w M d)) := by
  induction d with
  | zero => exact DepthTree.survives bad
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
end IslandPortGrove
