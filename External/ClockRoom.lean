import StripClock

namespace ClockRoom
open Filter StripClock IslandLadderLog

private theorem fifth (C : ℕ) : ∀ᶠ h : ℕ in atTop, C*(h.log2+1)^5≤h := by
  have s := (summable_pow_mul_geometric_of_norm_lt_one 5
    (by norm_num : ‖(1:ℝ)/2‖<1)).mul_left (2*(C:ℝ))
  obtain ⟨N,r⟩ := eventually_atTop.mp (s.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  filter_upwards [eventually_ge_atTop (2^N)] with h l
  have u : h≠0 := by have := Nat.two_pow_pos N;omega
  have m := (Nat.le_log2 u).mpr l
  have v := r (h.log2+1) (by omega)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← mul_div_assoc,div_lt_iff₀ (by positivity),
    one_mul,pow_succ (2:ℝ)] at v
  have z : C*(h.log2+1)^5≤2^h.log2 := by
    exact_mod_cast (by linarith : (C:ℝ)*((↑(h.log2+1):ℝ)^5)≤2^h.log2)
  exact z.trans (Nat.log2_self_le u)

theorem room (N : ℕ) : ∀ᶠ h : ℕ in atTop, 2*(12*step h+5)*span h*N≤h := by
  let C := 786442*1127*N
  filter_upwards [fifth (C^2*2),eventually_ge_atTop 1] with h l p
  let m := h.log2+1
  let s := ((h+1)*m).sqrt
  have w : 1≤s := Nat.le_sqrt.mpr (by unfold m;nlinarith)
  have g : 1≤m := by unfold m;omega
  have z : span h≤1127*m*s := by
    change 10*(8*m*(7*(s+1)))+7≤_
    nlinarith
  have r : 2*(12*step h+5) ≤ 786442*m := by unfold step m; omega
  have q : s^2≤2*h*m := (Nat.sqrt_le' _).trans (by gcongr;omega)
  have a : (C*m^2*s)^2≤h^2 := by
    calc
      _ = C^2*m^4*s^2 := by ring
      _ ≤ C^2*m^4*(2*h*m) := Nat.mul_le_mul_left _ q
      _ = (C^2*2*m^5)*h := by ring
      _ ≤ h^2 := by rw [pow_two h];exact Nat.mul_le_mul_right _ l
  calc
    _ ≤ 786442*m*(1127*m*s)*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul r z)
    _ = C*m^2*s := by unfold C; ring
    _ ≤ h := le_of_pow_le_pow_left₀ (by decide : 2≠0) (by omega) a

open Lean in
run_cmd do
  for (n,deps) in #[
      (``fifth, #[`summable_pow_mul_geometric_of_norm_lt_one]),
      (`ClockRoom.room, #[``fifth, `StripClock.span, `IslandLadderLog.step])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ClockRoom
