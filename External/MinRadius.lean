import MinArrival
namespace MinRadius
open Filter Topology TimedClock TimedFloor MinArrival RapidCut
noncomputable section
variable {n M x : ℕ}

def rad (n : ℕ) := Real.sqrt ((n:ℝ)*(n.log2+1:ℝ))
def radius (x : ℕ) := rad (bits x)

theorem mono (p : 0<M) (h : M≤x) : rad (bits M) ≤ radius x := by
  have g {a b : ℕ} (u : 0<a) (v : a ≤ b) : a.log2 ≤ b.log2 :=
    (Nat.le_log2 (u.trans_le v).ne').mpr ((Nat.log2_self_le u.ne').trans v)
  have w : bits M ≤ bits x := Nat.add_le_add_right (g p h) _
  have v := g (show 0<bits M by unfold bits;omega) w
  exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr w)
    (add_le_add (Nat.cast_le.mpr v) le_rfl) (by positivity) (by positivity))

theorem size (n : ℕ) : nominal n ≤ 70*(n.log2+1) := by
  have a : (base n).log2 = d n := by
    apply StreamClock.logarithm
    exact Finset.mem_Ico.mpr ⟨le_rfl,Nat.pow_lt_pow_right (by decide) (by omega)⟩
  unfold nominal limit bits
  rw [a]
  unfold d;omega

theorem clock (n : ℕ) : (RapidClock.error n:ℝ) ≤ 20000*rad n+1 := by
  have u : (scale n:ℝ) ≤ 50*(n.log2+1:ℝ) := by
    exact_mod_cast (show scale n ≤ 50*(n.log2+1) by have := RapidPath.logarithm n;omega)
  have j : Real.log (PortResidualMask.level n) ≤ 50*(n.log2+1:ℝ) := by
    linarith only [RapidCut.logBound n,u,Nat.cast_nonneg (α:=ℝ) (scale n)]
  have h : RapidClock.rad n n ≤ 10*rad n := by
    apply Real.sqrt_le_iff.mpr
    unfold rad
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) n)]
  have e := Nat.ceil_lt_add_one (by unfold RapidClock.rad IslandPortRatioFutureTail.radius
                                    positivity : 0 ≤ 2000*RapidClock.rad n n)
  unfold RapidClock.error
  linarith only [h,e]

theorem dominates (c : ℕ) : ∀ᶠ n in atTop, (c:ℝ)*(n.log2+1:ℝ) ≤ rad n := by
  filter_upwards [TimedFloor.room (c*c)] with n h
  have u : (c:ℝ)*c*(n.log2+1:ℝ) ≤ n := by exact_mod_cast h
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ n.log2+1)]

theorem control :
    ∀ᶠ n in atTop, (LoadPath.drift n:ℝ)+nominal n+d n+1 ≤ 20001*rad n := by
  filter_upwards [dominates 5000000] with n h
  have a : LoadPath.gap n + nominal n + d n + 2 ≤ 5000000*(n.log2+1) := by
    have y := RapidPath.logarithm n
    have b := size n
    unfold LoadPath.gap bottom d
    omega
  have r : (LoadPath.gap n:ℝ)+nominal n+d n+2 ≤ 5000000*(n.log2+1:ℝ) := by exact_mod_cast a
  unfold LoadPath.drift
  push_cast at h ⊢
  linarith only [clock n,r,h]
#print axioms control
end
end MinRadius
