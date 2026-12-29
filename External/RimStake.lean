import RimPeak
namespace RimStake
open Finset CrossScale Clock24 RimSlope
noncomputable section

def pot (p r : ℕ) : ℝ := 1/(p:ℝ) - r/(2*(p:ℝ)^2)
def last (t z : ℕ) := RimSlope.slope t z t

theorem improve (p r : ℕ) (v : 0<p) : pot p r ≤ pot (max p r) r := by
  rcases le_total r p with a|a
  · rw [max_eq_left a]
  rw [max_eq_right a]
  have b := v.trans_le a
  unfold pot
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-r)]

theorem fair (p r : ℕ) (v : 0<p) : pot (2*p) r + pot (2*p) (3*r) = pot p r := by
  unfold pot
  push_cast
  field_simp
  ring

theorem shadow (t z d : ℕ) :
    cap t (z+2^t*d) = cap t z ∧ last t (z+2^t*d) = last t z := by
  have s (i) (u : i ≤ t) : RimSlope.slope t (z+2^t*d) i = RimSlope.slope t z i := by
    have g := (DeepFork.shadow z (2^(t-i)*d) i).1
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le u] at g
    rw [RimSlope.slope,g];rfl
  exact ⟨sup_congr rfl fun i h => s i (Nat.le_of_lt_succ (mem_range.mp h)),s t le_rfl⟩

theorem step (t z : ℕ) : cap (t+1) z = max (2*cap t z) (last (t+1) z) := by
  unfold cap
  rw [range_add_one,sup_insert,max_comm]
  have g : (range (t+1)).sup (RimSlope.slope (t+1) z) = 2*(range (t+1)).sup (RimSlope.slope t z) := by
    have u (i) (h : i ∈ range (t+1)) : RimSlope.slope (t+1) z i = 2*RimSlope.slope t z i := by
      have a := mem_range.mp h
      rw [RimSlope.slope,RimSlope.slope,show t+1-i=t-i+1 by omega,pow_succ]
      ring
    apply le_antisymm
    · apply Finset.sup_le
      intro i h
      rw [u i h]
      exact Nat.mul_le_mul_left _ (le_sup (f:=RimSlope.slope t z) h)
    obtain ⟨i,h,e⟩ := exists_mem_eq_sup (range (t+1)) (nonempty_range_iff.mpr (by omega)) (RimSlope.slope t z)
    rw [e,←u i h]
    exact le_sup (f:=RimSlope.slope (t+1) z) h
  rw [g];rfl

theorem split (t z : ℕ) :
    pot (cap t z) (last t z) ≤ pot (cap (t+1) z) (last (t+1) z) +
      pot (cap (t+1) (z+2^t*3)) (last (t+1) (z+2^t*3)) := by
  rw [step,step t (z+2^t*3),(shadow t z 3).1]
  have p := positive t z
  refine le_trans ?_ (add_le_add (improve _ _ (by omega)) (improve _ _ (by omega)))
  have a : last (t+1) (z+2^t*3) = last (t+1) (z+2^t) := by
    rw [show z+2^t*3=z+2^t+2^(t+1)*1 by rw [pow_succ];ring,(shadow ..).2]
  rw [a,←fair _ _ p]
  have e (x) : last (t+1) x = 3^(odds x (t+1))*6 := by simp [last,RimSlope.slope]
  have f : last t z = 3^(odds z t)*6 := by simp [last,RimSlope.slope]
  rw [e,e,f]
  rcases FluxExcursion.branches z t with ⟨b,c⟩|⟨b,c⟩ <;>
    rw [b,c,pow_succ,show 3^odds z t*3*6=3*(3^odds z t*6) by ring]
  rw [add_comm]
#print axioms split
end
end RimStake
