-- Lean 4.30-rc2. Uniform separation at clocks slightly beyond the bit length.
import GuardClockTail
import ExitPrune
namespace GuardClockWall
open GuardClockTail GuardClockSlope GuardRunStack Clock24 CrossScale Real
open PrimitiveRoots WordCover ChargeLanding
noncomputable section

def Good (h x : ℕ) := ¬breach h x h

theorem paid (m : ℕ) : Summable (rate (fun h t => breach h (m+t) h)) := by
  have a : exp (-(1/32768:ℝ))<1 := by rw [exp_lt_one_iff];norm_num
  have s := (summable_geometric_of_lt_one (exp_pos _).le a).mul_left 4
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ s
  intro h
  have b := count h m
  have c := count h (m+2^h)
  have v : (tally (fun t => breach h (m+t) h) (2*2^h):ℝ) =
      tally (fun t => breach h (m+t) h) (2^h)+(tally (fun t => breach h (m+2^h+t) h) (2^h):ℝ) := by
    rw [GuardArmWalk.asSum,GuardArmWalk.asSum,GuardArmWalk.asSum,two_mul,Finset.sum_range_add]
    simp only [add_assoc]
  unfold rate
  change _ ≤ 4*exp (-(1/32768:ℝ))^h
  rw [v,← exp_nat_mul,show (h:ℝ)* -(1/32768:ℝ)= -(h/32768:ℝ) by ring,exp_neg,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem retain (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) (m : ℕ) :
    ¬Summable (rate (fun h t => P h t ∧ Good h (m+t))) := by
  intro e
  apply d
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ ((paid m).add e)
  intro h
  unfold rate
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (GuardRunPack.split _ _ _)

def Both (h t : ℕ) := Good h t ∧ Good h (t+1)
theorem transfer (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ Both h t)) := by
  have a := retain _ (retain _ d 0) 1
  simpa only [zero_add,add_comm 1,Both,and_assoc] using a

theorem regular {h x i : ℕ} (p : Good h x) (l : i≤h+h/128) : Regular h x i := by
  have u (j : ℕ) (b : j≤h) : 2*odds x j≤j+h/128 ∧ j≤2*odds x j+h/128 := by
    have v : ¬(j+h/128<2*odds x j ∨ 2*odds x j+h/128 < j) :=
      fun g => p ⟨j,b,g⟩
    omega
  unfold Regular
  by_cases a : i≤h
  · have := u i a;omega
  have w := u h le_rfl
  have v := splitOdds x h (i-h)
  rw [Nat.add_sub_of_le (by omega)] at v
  have b := Competition.oddsBound (run x h) (i-h)
  omega

theorem wall {h x i j : ℕ} (a : 128≤h) (l : 2^h≤x) (p : Both h x)
    (u : i≤h+h/128) (v : j≤h+h/128) (z : i≠j) :
    2^(h/2)<ClockSpread.gap (run x i) (run (x+1) j) := by
  by_contra! g
  have r := regular p.1 u
  have t := regular p.2 v
  by_cases b : j≤ i
  · rw [← Nat.add_sub_of_le b] at g r u
    have := spread a l le_rfl (Nat.le_succ _) (by omega : x≤x+1) le_rfl u r t g
    omega
  have c : i≤j := by omega
  rw [← Nat.add_sub_of_le c] at g t v
  unfold ClockSpread.gap at g
  rw [add_comm] at g
  have := spread a l (by omega : x≤x+1) le_rfl le_rfl (Nat.le_succ _) v t r g
  omega

#print axioms wall
#print axioms transfer
end
end GuardClockWall
