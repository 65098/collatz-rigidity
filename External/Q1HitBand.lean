-- Lean 4.30.0-rc2. Import Q1_HitClock (MinDensity).
import Q1HitClock

/-! A two-sided clock estimate for first visits. The cost of shifting
from the first visit to the global minimum is bounded in both directions. -/
namespace Q1HitBand
open CrossScale Clock24 MinOrdinary MinDrift MinRadius Q1HitClock TimedPrefix
open Classical
noncomputable section

def ahead (x : ℕ) := Nat.find (TimedMinimum.attain x)

theorem after {x z j t : ℕ} (m : MinArrival.first z j) (u : run z t=x) :
    j ≤ t + ahead x := by
  by_contra! g
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show t≤j by omega)
  have a := m.2 _ g
  have b : run x (ahead x) ≤ run x d := Nat.find_spec (TimedMinimum.attain x) d
  rw [f,shifted,shifted,u] at a
  exact b.not_gt a

theorem oddsStep {z i j K : ℕ} (a : i ≤ j+K) : odds z i ≤ odds z j+K := by
  obtain ⟨s,c⟩ := Nat.exists_eq_add_of_le a
  have w : odds z i ≤ odds z (j+K) := by
    rw [c,ChargeLanding.splitOdds]
    omega
  rw [ChargeLanding.splitOdds] at w
  have := oddsBound (run z j) K
  omega

theorem band {x z : ℕ} (r : ready z) (h : ∃ t, run z t=x) :
    Real.log z - 25000*radius z - D*ahead x ≤ D*odds z (Nat.find h) ∧
    D*odds z (Nat.find h) ≤ Real.log z + 25000*radius z + D*lag x := by
  obtain ⟨j,f,_,b,_⟩ := r
  have a : (odds z j:ℝ) ≤ odds z (Nat.find h)+(ahead x:ℝ) := by
    exact_mod_cast oddsStep (z:=z) (after f (Nat.find_spec h))
  have c : (odds z (Nat.find h):ℝ) ≤ odds z j+(lag x:ℝ) := by
    exact_mod_cast oddsStep (z:=z) (before f.1 h)
  obtain ⟨l,u⟩ := abs_le.mp b.2.1
  exact ⟨by linarith only [l,mul_le_mul_of_nonneg_left a driftPos.le],
    by linarith only [u,mul_le_mul_of_nonneg_left c driftPos.le]⟩

def Inside (x A B j : ℕ) : Prop :=
  (A:ℝ)*Real.log 2 - 25000*radius (2^B) - D*ahead x ≤ D*j ∧
  D*j ≤ (B:ℝ)*Real.log 2 + 25000*radius (2^B) + D*lag x

theorem dyadic {x z A B : ℕ} (r : ready z) (h : ∃ t, run z t=x)
    (a : 2^A ≤ z) (b : z < 2^B) : Inside x A B (odds z (Nat.find h)) := by
  have p := (Nat.two_pow_pos A).trans_le a
  have l := Real.log_le_log (by positivity : (0:ℝ)<2^A)
    (show (2:ℝ)^A≤z by exact_mod_cast a)
  have u := Real.log_le_log (by positivity : (0:ℝ)<z)
    (show (z:ℝ)≤2^B by exact_mod_cast b.le)
  rw [Real.log_pow] at l u
  have v : radius z ≤ radius (2^B) := MinRadius.mono p b.le
  obtain ⟨e,f⟩ := band r h
  exact ⟨by linarith only [l,v,e],by linarith only [u,v,f]⟩

theorem length {x A B i j : ℕ} (a : Inside x A B i) (b : Inside x A B j) :
    D*((j:ℝ)-i) ≤ ((B:ℝ)-A)*Real.log 2 + 50000*radius (2^B) + D*(ahead x+(lag x:ℝ)) :=
  by linarith only [a.1,b.2]

theorem simultaneous : sparse (fun z => ∃ x : ℕ, ∃ h : ∃ t, run z t=x,
    ∃ A B : ℕ, 2^A ≤ z ∧ z < 2^B ∧ ¬Inside x A B (odds z (Nat.find h))) := by
  apply TimedPrefix.subset MinDensity.joint
  rintro z _ ⟨_,h,_,_,a,b,w⟩ r
  exact w (dyadic r h a b)

#print axioms after
#print axioms band
#print axioms dyadic
#print axioms length
#print axioms simultaneous
end
end Q1HitBand
