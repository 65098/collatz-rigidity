-- Lean 4.30.0-rc2. Import the existing MinDensity bridge.
import MinDensity

/-! One sparse exceptional set works for every target simultaneously.
The target-dependent delay is a finite maximum of first hitting times
from smaller points that actually reach the target. -/
namespace Q1HitClock
open Finset Classical CrossScale Clock24 MinOrdinary TimedPrefix
noncomputable section

def lag (x : ℕ) : ℕ :=
  (range (x+1)).sup fun y => if h : ∃ s, run y s = x then Nat.find h else 0

theorem small {x y : ℕ} (m : y ≤ x) (h : ∃ s, run y s = x) :
    ∃ s ≤ lag x, run y s = x := by
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  have u := le_sup (s:=range (x+1))
    (f:=fun y => if e : ∃ s, run y s = x then Nat.find e else 0)
    (mem_range.mpr (show y < x+1 by omega))
  simpa only [dif_pos h,lag] using u

theorem oddsBound (z i : ℕ) : odds z i ≤ i := by
  induction i with
  | zero => simp [odds]
  | succ i a => rw [odds]; omega

theorem before {x z j : ℕ} (m : ∀ r, run z j ≤ run z r)
    (h : ∃ t, run z t = x) : Nat.find h ≤ j + lag x := by
  obtain ⟨r,e⟩ := show ∃ r, run z r = x from h
  by_cases b : r ≤ j
  · exact (Nat.find_min' h e).trans (by omega)
  have l : run z j ≤ x := (m r).trans e.le
  obtain ⟨s,d,g⟩ := small l ⟨r-j,by rw [←shifted,Nat.add_sub_of_le (by omega : j≤r),e]⟩
  exact (Nat.find_min' h (show run z (j+s) = x by rw [shifted,g])).trans (by omega)

theorem logBound {z H : ℕ} (p : 0<z) (u : z<2^H) :
    Real.log z ≤ (H:ℝ)*0.6931471808 := by
  have a := Real.log_le_log (by positivity : (0:ℝ)<z)
    (show (z:ℝ) ≤ 2^H by exact_mod_cast u.le)
  rw [Real.log_pow] at a
  exact a.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity))

theorem first {z x H : ℕ} (p : 0<z) (r : ready z)
    (u : z<2^H) (h : ∃ t, run z t=x) :
    Nat.find h ≤ lag x + 482*H/100 ∧ odds z (Nat.find h) ≤ lag x + 241*H/100 := by
  obtain ⟨j,f,_,_,b⟩ := r
  have l := before f.1 h
  have a := logBound p u
  have d : 100*j ≤ 482*H := by
    exact_mod_cast (show (100:ℝ)*j ≤ 482*H by linarith only [b.1,a,Nat.cast_nonneg (α:=ℝ) H])
  have e : 100*odds z j ≤ 241*H := by
    exact_mod_cast (show (100:ℝ)*odds z j ≤ 241*H by linarith only [b.2.1,a,Nat.cast_nonneg (α:=ℝ) H])
  obtain ⟨s,c⟩ := Nat.exists_eq_add_of_le l
  have w : odds z (Nat.find h) ≤ odds z (j+lag x) := by
    rw [c,ChargeLanding.splitOdds]
    omega
  rw [ChargeLanding.splitOdds] at w
  have := oddsBound (run z j) (lag x)
  omega

theorem initialHit {z x H : ℕ} (p : 0<z) (r : ready z) (u : z<2^H)
    (h : ∃ t, run z t=x) :
    ∃ t ≤ lag x + 482*H/100, run z t = x ∧ odds z t ≤ lag x + 241*H/100 ∧
      ∀ s<t, run z s ≠ x := by
  obtain ⟨a,b⟩ := first p r u h
  exact ⟨Nat.find h,a,Nat.find_spec h,b,fun _ d => Nat.find_min h d⟩

theorem point {z x : ℕ} (p : 0<z) (r : ready z) (h : ∃ t, run z t=x) :
    ∃ t ≤ lag x + 5 + 5*z.log2, run z t=x ∧ odds z t ≤ lag x + 3 + 3*z.log2 := by
  have b : z<2^(z.log2+1) :=
    lt_of_not_ge fun e => ((Nat.le_log2 p.ne').mpr e).not_gt (Nat.lt_succ_self _)
  obtain ⟨t,l,e,f,_⟩ := initialHit p r b h
  exact ⟨t, by omega,e,by omega⟩

theorem joint : sparse (fun z => ∃ x : ℕ, (∃ t, run z t=x) ∧
    ¬ ∃ t ≤ lag x + 5 + 5*z.log2, run z t=x ∧ odds z t ≤ lag x + 3 + 3*z.log2) := by
  apply TimedPrefix.subset MinDensity.joint
  rintro z p ⟨x,h,b⟩ r
  exact b (point p r h)

theorem fixed (x : ℕ) : sparse (fun z => (∃ t, run z t = x) ∧
    ¬ ∃ t ≤ lag x + 5 + 5*z.log2, run z t = x) := by
  apply TimedPrefix.subset MinDensity.joint
  rintro z p ⟨h,b⟩ r
  obtain ⟨t,l,e,_⟩ := point p r h
  exact b ⟨t,l,e⟩

#print axioms small
#print axioms before
#print axioms first
#print axioms initialHit
#print axioms point
#print axioms joint
#print axioms fixed
end
end Q1HitClock
