import RapidPath
import LandingSpan
namespace RapidClock
open CrossScale Clock24 Finset FloorVisits GuardClockTail IslandPortRatioFutureTail
open PortResidualMask RapidCut
noncomputable section
variable {n y b z t : ℕ}

def rad (n h : ℕ) := radius h (level n)
def error (n : ℕ) := ⌈2000*rad n n⌉₊

theorem mono (n : ℕ) {i j : ℕ} (u : i ≤ j) : rad n i ≤ rad n j := by
  unfold rad radius
  have p : 0<level n := by unfold level fee IslandPortRatioRelayFiber.steps;positivity
  have g := Real.log_nonneg (show (1:ℝ) ≤ level n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.ne')
  gcongr

theorem decay (n h : ℕ) : 2000*rad n (RapidCut.next n h) ≤ 1999*rad n h := by
  have q : 1000*(RapidCut.next n h:ℝ) ≤ 999*h := by
    exact_mod_cast (show 1000*RapidCut.next n h ≤ 999*h by unfold RapidCut.next;split <;> omega)
  have p : 0<level n := by unfold level fee IslandPortRatioRelayFiber.steps;positivity
  have g := Real.log_nonneg (show (1:ℝ) ≤ level n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.ne')
  unfold rad radius
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right q g,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) g]

theorem segment (a : y ≤ 2^n) (e : y ∉ blocked n)
    (p : bottom n ≤ b) (l : Landing (2^b) y z t) (u : t ≤ 5*n)
    (h : ℕ) (v : b ≤ h) (r : h ≤ n) (i : ℕ) (w : i ≤ t)
    (hit : Landing (2^h) y (run y i) i) :
    |dev (run y i) (t-i)| ≤ 2000*rad n h := by
  induction h using Nat.strong_induction_on generalizing i with
  | h h ih =>
    have rn : 0 ≤ rad n h := Real.sqrt_nonneg _
    have pos : 0 < b := by unfold bottom at p;omega
    by_cases low : run y i ≤ 2^(h-1)
    · by_cases eq : b=h
      · have j : t=i := le_antisymm (le_of_not_gt fun o =>
          (l.2.2 i o).not_ge (eq.symm ▸ hit.2.1)) w
        simp [j,dev,odds]; positivity
      have m : Landing (2^(h-1)) y (run y i) i :=
        ⟨rfl,low,fun j J => (Nat.pow_le_pow_right (by decide) (Nat.sub_le h 1)).trans_lt (hit.2.2 j J)⟩
      exact (ih (h-1) (by omega) (by omega) (by omega) i w m).trans
        (mul_le_mul_of_nonneg_left (mono n (Nat.sub_le h 1)) (by norm_num))
    have ok := DensityDescent.regular a e r hit (by omega) (by omega)
    have seg (j : ℕ) (J : j ≤ h) : |dev (run y i) j| ≤ rad n h :=
      (ok j J).trans (mono n J)
    by_cases short : t-i ≤ h
    · exact (seg _ short).trans (by linarith)
    let k := RapidCut.next n h
    have d : run y (i+h) ≤ 2^k := by
      rw [shifted]
      exact descent ok (p.trans v) hit.2.1
    have g : b < k := by
      by_contra! o
      exact (l.2.2 (i+h) (by omega)).not_ge (d.trans (Nat.pow_le_pow_right (by decide) o))
    obtain ⟨j,m,F⟩ := FloorUnion.least (P:=fun j => run y j ≤ 2^k) ⟨i+h,d⟩
    have jh := F (i+h) d
    have kh : k < h := (payment (p.trans v)).1
    have ij : i ≤ j := le_of_not_gt fun o => (hit.2.2 j o).not_ge
      (m.trans (Nat.pow_le_pow_right (by decide) kh.le))
    have L : Landing (2^k) y (run y j) j := ⟨rfl,m,fun a b => lt_of_not_ge fun c => (F a c).not_gt b⟩
    have tail := ih k kh g.le (by omega) j (by omega) L
    have add : dev (run y i) (t-i) = dev (run y i) (j-i)+dev (run y j) (t-j) := by
      unfold dev
      rw [show t-i = j-i+(t-j) by omega,ChargeLanding.splitOdds,←shifted,Nat.add_sub_of_le ij]
      push_cast
      ring
    rw [add]
    apply (abs_add_le ..).trans
    exact (add_le_add (seg _ (by omega : j-i ≤ h)) tail).trans (by unfold k;linarith only [decay n h])

theorem clock (a : y ≤ 2^n) (e : y ∉ blocked n)
    (p : bottom n ≤ b) (v : b ≤ n) (l : Landing (2^b) y z t) (u : t ≤ 5*n) :
    |dev y t| ≤ error n := by
  have g := segment a e p l u n v le_rfl 0 (Nat.zero_le _) ⟨rfl,a,by simp⟩
  simp only [run,Nat.sub_zero] at g
  exact g.trans (Nat.le_ceil _)
#print axioms clock
end
end RapidClock
