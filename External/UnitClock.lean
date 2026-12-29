import UnitBudgetLayer
import PeriodFloor
import PeriodCap

/-! A unit floor transfers all positive depths to all later depths,
charging the floor constant once, independently of the time difference. -/
namespace UnitClock
open Finset StreamEdge PeriodAtom PeriodMoment PeriodFloor PeriodCap
noncomputable section

theorem congr_rho {n x y : ℕ} (h : x ≡ y [MOD 3^n]) :
    rho n x = rho n y := by
  unfold rho
  rw [(ZMod.natCast_eq_natCast_iff x y (3^n)).mpr h]

theorem multiple {y : ℕ} (h : y % 3 = 0) : rho 1 y = 0 := by
  have a := PeriodAtom.step 0 y
  have b : rho 1 (2*y) = rho 1 y := congr_rho (by
    change 2*y % 3 = y % 3
    omega)
  rw [no_branch 0 y (by omega)] at a
  linarith only [a,b]

theorem advance {n r : ℕ} {d : ℝ} (a : ∀ y, d * rho n y ≤ rho (n+r) y)
    (y : ℕ) : d * rho (n+1) y ≤ rho (n+1+r) y := by
  rw [show n+1+r=n+r+1 by omega]
  let N := n+r+1
  let f := fun z => rho (n+r+1) z - d * rho (n+1) z
  obtain ⟨x,_,m⟩ := exists_min_image (range (3^N)) f
    ⟨0,mem_range.mpr (by positivity)⟩
  have least (z : ℕ) : f x ≤ f z := by
    have g := m _ (mem_range.mpr (Nat.mod_lt z (show 0<3^N by positivity)))
    have e : z % 3^N ≡ z [MOD 3^N] := Nat.mod_mod _ _
    have l : n+1 ≤ N := by unfold N; omega
    unfold f at g ⊢
    rwa [congr_rho e, congr_rho (Nat.ModEq.of_dvd (pow_dvd_pow 3 l) e)] at g
  have b : d * branch n x ≤ branch (n+r) x := by
    by_cases u : x%3=2
    · have v : 2*x%3=1 := by omega
      rw [UnitBudgetLayer.branch_exact _ _ v,UnitBudgetLayer.branch_exact _ _ v]
      exact a _
    rw [no_branch n x u,no_branch (n+r) x u,mul_zero]
  have c := least (2*x)
  have p := least y
  unfold f at c p
  linarith only [b,c,p,PeriodAtom.step (n+r) x,congrArg (fun z : ℝ => d*z) (PeriodAtom.step n x)]

variable {c : ℝ}

theorem compare (floor : Floor c) (pos : 0<c) {k : ℕ} (hk : 1 ≤ k) (r y : ℕ) :
    c/2 * rho k y ≤ rho (k+r) y := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    by_cases u : y%3=0
    · rw [multiple u,mul_zero]
      exact StreamEdge.pos ..
    have h := PeriodAtom.bound 1 y
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left h (show 0≤c/2 by positivity)).trans
      (by linarith only [floor (1+r) y u])
  | succ n _ ih => exact advance ih y

theorem weighted (floor : Floor c) (pos : 0<c) {k : ℕ} (hk : 1 ≤ k) (r y : ℕ) :
    c/2 * v k y ≤ v (k+r) y := by
  rw [v,v,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (compare floor pos hk r y) (by positivity)


theorem scale {d x : ℝ} (p : 0 ≤ d) (u : d ≤ 1) (a : 0 ≤ x) :
    d^2 * cap x ≤ cap (d*x) := by
  have h : d * min x 1 ≤ min (d*x) 1 := le_min
    (mul_le_mul_of_nonneg_left (min_le_left _ _) p)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) p).trans (by simpa using u))
  unfold cap
  convert mul_le_mul_of_nonneg_left h (mul_nonneg p a) using 1
  ring

theorem peak (floor : Floor c) (pos : 0<c) {N : ℕ} (hn : 1 ≤ N) (E : Finset ℕ) :
    (c/2)^2 * (∑ y ∈ E, cap ((Icc 1 N).sup' (nonempty_Icc.mpr hn) (fun k => v k y))) ≤
      ∑ y ∈ E, cap (v N y) := by
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  obtain ⟨k,hk,e⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hn) (fun k => v k y)
  rw [e]
  have u := (floor 1 1 (by decide)).trans (PeriodAtom.bound 1 1)
  rw [pow_one] at u
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  have t := weighted floor pos a (N-k) y
  rw [Nat.add_sub_of_le b] at t
  exact (scale (by positivity) (by linarith only [u]) (v_nonneg k y)).trans
    (cap_mono (mul_nonneg (by positivity) (v_nonneg ..)) t)

#print axioms peak
#print axioms advance
#print axioms compare
#print axioms weighted
end
end UnitClock

