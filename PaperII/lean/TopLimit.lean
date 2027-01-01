import TopUpper
namespace Assembly
open RankAudit RankAudit.Clock Q2Audit Finset Filter Topology
theorem cb (n : ℕ) : (n+1).centralBinom ≤ 4*n.centralBinom := by
  have a (r : ℕ) : (2*n+1).choose r ≤ 2*n.centralBinom := by
    cases r with
    | zero =>
      have u := Nat.choose_le_centralBinom 0 n
      rw [Nat.choose_zero_right] at u ⊢
      omega
    | succ r =>
      rw [Nat.choose_succ_succ,two_mul n.centralBinom]
      exact Nat.add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(n+1)=2*n+1+1 by omega,Nat.choose_succ_succ]
  exact (Nat.add_le_add (a _) (a _)).trans (by omega)

theorem numerator {Y b n : ℕ} (g : Regime Y (roof Y (n+1)) b n) :
    let W := shell Y (roof Y (n+1)) b (n+1)
    (∑ y ∈ W.targets, ((top (W.rows y) y (n+1)).card:ℝ)) ≤
    16*n.centralBinom*((Y:ℝ)/3^(n+1)) := by
  intro W
  have hy := g.room
  have a := topUpper Y b (n+1) (by have : 0 < (3:ℕ)^(n+1) := (by positivity);omega)
  have k : Y/3^(n+1)+1 ≤ 2*(Y/3^(n+1)) := by
    have := Nat.div_pos (show 3^(n+1) ≤ Y by omega) (by positivity)
    omega
  rw [← Nat.cast_sum]
  apply (Nat.cast_le (α:=ℝ) |>.mpr (a.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (cb n)) k))).trans
  have u := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mul_div_le Y (3^(n+1)))
  push_cast at u ⊢
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n.centralBinom)]

variable {Y b : ℕ → ℕ}
def Wide (b : ℕ → ℕ) := Tendsto (fun d => d - b d) atTop atTop
def Many : Prop := ∀ K : ℕ, ∀ᶠ n in atTop,
    (K:ℝ)*n.centralBinom*((Y (n+1):ℝ)/3^(n+1)) ≤
    32*(highWindow Y b (n+1)).mass

theorem topZero (h : Tall Y b) (m : Many (Y:=Y) (b:=b)) :
    Tendsto (fun d => Q1Sync.topCost (highWindow Y b d) d) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun _ => hr.trans_le (Window.cost_nonneg fun _ _ => Nat.cast_nonneg _)
  intro r hr
  obtain ⟨K,hk⟩ := exists_nat_gt (512/r)
  have kp : (0:ℝ) < K := lt_trans (by positivity) hk
  have a := (div_lt_iff₀ hr).mp hk
  filter_upwards [h.shift,m K] with n g f
  change (∑ y ∈ (highWindow Y b (n+1)).targets,
    ((top ((highWindow Y b (n+1)).rows y) y (n+1)).card:ℝ)) /
    (highWindow Y b (n+1)).mass < r
  have pos : 0 < (highWindow Y b (n+1)).mass := g.massPos
  rw [div_lt_iff₀ pos]
  apply lt_of_le_of_lt (numerator g)
  apply lt_of_mul_lt_mul_left _ kp.le
  linarith only [mul_lt_mul_of_pos_right a pos,f]
#print axioms topZero
