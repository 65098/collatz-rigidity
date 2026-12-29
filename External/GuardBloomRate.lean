-- Lean 4.30.0-rc2. Width and depth from cumulative true mass, with a common deadline.
import GuardBloomWindow
namespace GuardBloomRate
open GuardBloomCost GuardSourceTower GuardSourceGrid GuardBloomWindow DepthPool Classical Filter
noncomputable section

def level (h : ℕ) := Nat.findGreatest (fun k => 2*cost k (k+1)≤M h+2) h
def Dense (h H w d : ℕ) := 2^h<(h+1)^2*(rows (clip H) w d h).card
theorem growing : Monotone level := by
  intro h j l
  exact Nat.findGreatest_mono (fun _ a => a.trans (by linarith [GuardBloomWindow.mono l])) l

theorem nonneg (h : ℕ) : 0≤M h := by
  unfold M total
  exact Finset.sum_nonneg (fun _ _ => by unfold mass;positivity)
theorem upper (h : ℕ) : 2*cost (level h) (level h+1) ≤ M h+2 := by
  apply Nat.findGreatest_spec (P:=fun k => 2*cost k (k+1)≤M h+2) (Nat.zero_le h)
  simp [cost,nonneg]
theorem large (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (C : ℝ) : ∃ H, C<M H := by
  by_contra! b
  exact DepthTree.survives bad (summable_of_sum_range_le
    (fun i => by unfold mass;positivity) b)
theorem grows (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) : Tendsto level atTop atTop := by
  apply tendsto_atTop.2
  intro k
  obtain ⟨u,p⟩ := large bad (2*cost k (k+1))
  filter_upwards [eventually_ge_atTop u,eventually_ge_atTop k] with h a b
  exact Nat.le_findGreatest (P:=fun i => 2*cost i (i+1)≤M h+2) b
    (by linarith [GuardBloomWindow.mono a])

theorem step (h : ℕ) : M (h+1)≤M h+1 := by
  unfold M total
  rw [Finset.sum_range_succ]
  apply add_le_add_right
  unfold mass
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Finset.card_le_card (fitsPool h)).trans (Finset.card_range _).le

theorem window (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (N : ℕ) :
    ∃ h H, N≤h ∧ h<H ∧ M H≤2*(M h+reserve+1)+1 ∧
      Dense h H (level H) (level H+1) := by
  let C := 2*(M N+reserve+1)
  have e := large bad C
  let H := Nat.find e
  have g : C<M H := Nat.find_spec e
  have l : M N+reserve+cost (level H) (level H+1)<M H := by
    unfold C at g;linarith [upper H]
  obtain ⟨h,a,b,v⟩ := GuardBloomWindow.select l
  refine ⟨h,H,a,b,?_,v⟩
  have q : M (H-1)≤C := not_lt.mp (Nat.find_min e (show H-1<H by omega))
  have m := step (H-1)
  rw [Nat.sub_add_cancel (by omega)] at m
  unfold C at q
  linarith [GuardBloomWindow.mono a]

theorem shrink {h H w d : ℕ} (v : Dense h H (level H) (level H+1))
    (a : w≤level H) (b : d≤level H+1) : Dense h H w d := by
  have f : Fits (clip H) := fun j => (GuardBloomWindow.sub H j).trans (fitsPool j)
  exact lt_of_lt_of_le v (Nat.mul_le_mul_left _ (Finset.card_le_card
    ((wide f (fun _ => Finset.Subset.refl _) a h).trans (shorter w h b))))

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ H, h<H ∧ M H≤2*(M h+reserve+1)+1 ∧
      Dense h H (level h) (level h+1) := by
  apply frequently_atTop.2
  intro N
  obtain ⟨h,H,a,b,c,v⟩ := window bad N
  exact ⟨h,a,H,b,c,shrink v (growing b.le) (Nat.succ_le_succ (growing b.le))⟩
#print axioms grows
#print axioms window
#print axioms often
end
end GuardBloomRate
