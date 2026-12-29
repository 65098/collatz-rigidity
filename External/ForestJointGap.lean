import ForestJointSafe
namespace ForestJointGap
open GuardLinkWordTight GuardLinkWordBand GuardLinkPoolPhase ForestGateFamily ForestGateUniversal ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette GuardDualSlope GuardDualTable StripTriStamp IslandPortRatioRelay
variable {n d : ℕ} {P Q : Pair n}

theorem small (h : 2^128≤n) (p : real P) (l : d≤height n)
    (j : Col n) (b : Bool) {u : ℤ} (e : |u|≤(2:ℤ)^(cut n-d-1)) :
    (2:ℤ)^d*|(a P j b:ℤ)*u| < m P j b := by
  have pos : 0<(a P j b:ℤ) := by unfold a IslandPortRatioRelay.mult;split <;> positivity
  have z : 0<(n+1)^6 := by positivity
  have t : d+(cut n-d-1)<cut n := by unfold cut height at *;omega
  rw [abs_mul,abs_of_pos pos,mul_left_comm]
  apply lt_of_lt_of_le _ (slope h p j b)
  apply mul_lt_mul_of_pos_left _ pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity))
  rw [←pow_add]
  exact pow_lt_pow_right₀ (by decide) t

theorem one (h : 2^128≤n) (p : real P) (l : d≤height n)
    (j : Col n) (b : Bool) :
    (2:ℤ)^d*|(a P j b:ℤ)*1| < m P j b := by
  apply small h p l
  rw [abs_one]
  exact one_le_pow₀ (by decide)

theorem equal (p : real P) (q : real Q) (k : key P=key Q)
    {x y X Y} (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows Q)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (g : value P j b y=value Q j b Y)
    (e : (2:ℤ)^d * |err P Q j b x X-err P Q j b y Y| < a P j b) :
    delta P Q x X=delta P Q y Y := by
  have pos : 0<(a P j b:ℤ) := by unfold a IslandPortRatioRelay.mult;split <;> positivity
  rw [line p q k s t S T h g,abs_mul,abs_of_pos pos,mul_left_comm] at e
  by_contra ne
  have w : (1:ℤ) ≤ |delta P Q x X-delta P Q y Y| := by have := abs_pos.mpr (sub_ne_zero.mpr ne);omega
  exact e.not_ge (le_mul_of_one_le_right pos.le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by decide)) w))

open Lean in
run_cmd do
  for (n, dep) in #[(`ForestJointGap.small,`GuardLinkWordTight.slope),
      (`ForestJointGap.one,`ForestJointGap.small),(`ForestJointGap.equal,`GuardLinkWordTight.line)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJointGap
