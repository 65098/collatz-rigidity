import RightStrip
namespace RightScreen
open RightStrip SummitResidue Clock24 CrossScale PrimitiveRoots OddCharge WordCover Classical

theorem earlier {i t u : ℕ} (p : t ≤ u) (a : i<2^u) (b : Bad u i) : Bad t (i%2^t) := by
  have z : run (2^u+i) t ≠ run (2^u+i+1) t := by
    intro e
    apply (realBad a).mpr b
    have h (x : ℕ) : run x u = run (run x t) (u-t) := by
      conv => lhs; rw [←Nat.add_sub_of_le p, shifted]
    rw [h,h (2^u+i+1),e]
  have w : (2^u+i)%2^t=i%2^t := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 p),zero_add,Nat.mod_mod]
  simpa only [w] using project z

theorem anti : Antitone frac := by
  intro t u p
  have a : tally (Bad u) (2^u) ≤ 2^(u-t)*tally (Bad t) (2^t) := by
    rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(u-t)), ←pow_add,Nat.sub_add_cancel p]
    apply HubVariance.mono
    intro i ai
    by_cases e : Bad u i
    · simp [bit,e,earlier p ai e]
    · simp [bit,e]
  unfold frac
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity))
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,←pow_add,Nat.sub_add_cancel p,mul_comm]

theorem lower {h H : ℕ} (p : h ≤ H*H) (q : 0<H) : 2 ≤ 9*H*frac h := by
  have v := (FuseSharp.both.choose_spec H (2^(H*H)) q le_rfl).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (anti p) (by positivity))
  rw [term,FuseSharp.term,←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact v

theorem noEnvelope (k : ℕ → ℕ) (p : ∀ h, k h ≤ h) (g : ℕ → ℝ)
    (q : ∀ h, frac (k h) ≤ g h) : ¬Summable g := by
  intro h
  exact obstruction (Summable.of_nonneg_of_le (fun _ => by unfold frac; positivity)
    (fun i => (anti (p i)).trans (q i)) h)

#print axioms earlier
#print axioms anti
#print axioms lower
#print axioms noEnvelope
end RightScreen
