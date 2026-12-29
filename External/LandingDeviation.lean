import LandingTotal

namespace LandingDeviation
open CrossScale Clock24 Finset FloorVisits GuardClockTail IslandPortRatioFutureTail
open PortResidualMask PortResidualDrop DensityDescent
noncomputable section
variable {n y b z t : ℕ}

theorem segment (a : y ≤ 2^n) (e : y ∉ blocked n)
    (p : stop n ≤ b) (l : Landing (2^b) y z t) (u : t ≤ 5*n)
    (h : ℕ) (v : b ≤ h) (r : h ≤ n) (i : ℕ) (w : i ≤ t)
    (hit : Landing (2^h) y (run y i) i) :
    (b:ℝ) * |dev (run y i) (t-i)| ≤ 5*h*radius n (level n) := by
  have rn : 0 ≤ radius n (level n) := Real.sqrt_nonneg _
  induction h using Nat.strong_induction_on generalizing i with
  | h h ih =>
    have pos : 0 < b := by unfold stop at p;omega
    by_cases low : run y i ≤ 2^(h-1)
    · by_cases eq : b=h
      · have j : t=i := le_antisymm (le_of_not_gt fun o =>
          (l.2.2 i o).not_ge (eq.symm ▸ hit.2.1)) w
        simp [j,dev,odds]; positivity
      have m : Landing (2^(h-1)) y (run y i) i :=
        ⟨rfl,low,fun j J => (Nat.pow_le_pow_right (by decide) (Nat.sub_le h 1)).trans_lt (hit.2.2 j J)⟩
      exact (ih (h-1) (by omega) (by omega) (by omega) i w m).trans
        (mul_le_mul_of_nonneg_right (by gcongr; omega) rn)
    have ok := regular a e r hit (by omega) (by omega)
    have seg (j : ℕ) (J : j ≤ h) : |dev (run y i) j| ≤ radius n (level n) := by
      apply (ok j J).trans
      unfold radius
      by_cases o : level n = 0
      · simp [o]
      have lg := Real.log_nonneg (show (1:ℝ) ≤ level n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr o)
      gcongr
      omega
    by_cases short : t-i ≤ h
    · exact mul_le_mul (by exact_mod_cast (by omega : b ≤ 5*h)) (seg _ short)
        (abs_nonneg _) (by positivity)
    let k := 4*h/5
    have d : run y (i+h) ≤ 2^k := by
      rw [shifted]
      exact drop ok (p.trans v) hit.2.1
    have g : b < k := by
      by_contra! o
      exact (l.2.2 (i+h) (by omega)).not_ge (d.trans (Nat.pow_le_pow_right (by decide) o))
    obtain ⟨j,m,F⟩ := FloorUnion.least (P:=fun j => run y j ≤ 2^k) ⟨i+h,d⟩
    have jh := F (i+h) d
    have kh : k < h := by unfold k; omega
    have ij : i ≤ j := le_of_not_gt fun o => (hit.2.2 j o).not_ge
      (m.trans (Nat.pow_le_pow_right (by decide) kh.le))
    have L : Landing (2^k) y (run y j) j := ⟨rfl,m,fun a b => lt_of_not_ge fun c => (F a c).not_gt b⟩
    have tail := ih k kh g.le (by omega) j (by omega) L
    have split : dev (run y i) (t-i) = dev (run y i) (j-i)+dev (run y j) (t-j) := by
      unfold dev
      rw [show t-i = j-i+(t-j) by omega,ChargeLanding.splitOdds,←shifted,Nat.add_sub_of_le ij]
      push_cast
      ring
    rw [split]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : (0:ℝ) ≤ b)).trans
    have money : (b:ℝ)+5*k ≤ 5*h := by exact_mod_cast (by unfold k;omega : b+5*k ≤ 5*h)
    linarith only [tail,mul_le_mul_of_nonneg_right money rn,
      mul_le_mul_of_nonneg_left (seg (j-i) (by omega)) (by positivity : (0:ℝ) ≤ b)]

def error (s : ℕ) := ⌈25*radius (bits s) (level (bits s))⌉₊

theorem clock {s : ℕ} (large : 2^40 ≤ s) (half : s/2 ≤ b) (hi : b ≤ s)
    (a : y ≤ 2^bits s) (e : y ∉ blocked (bits s))
    (l : Landing (2^b) y z t) (u : t ≤ 5*bits s) :
    |dev y t| ≤ error s := by
  have w := LandingLinear.clocks large
  unfold IslandPortRatioRelayFiber.steps at w
  have g := (LandingLinear.margin large).trans half
  have d := segment a e g l u (bits s) (hi.trans (width s).2.2) le_rfl 0 (Nat.zero_le _)
    ⟨rfl,a,by simp⟩
  simp only [run,Nat.sub_zero] at d
  apply le_trans _ (Nat.le_ceil _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b by exact_mod_cast (by omega : 0<b))
  have f : 5*(bits s:ℝ) ≤ 25*b := by exact_mod_cast (by omega : 5*bits s ≤ 25*b)
  linarith only [d,mul_le_mul_of_nonneg_right f (show 0 ≤ radius (bits s) (level (bits s)) from Real.sqrt_nonneg _)]
#print axioms clock
end
end LandingDeviation
