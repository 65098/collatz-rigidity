import ForestOddMask

namespace ForestOddMaskInj
open ForestGateFamily FloorVisits IslandPortRatioRelayDrop Clock24 CrossScale ForestOddRank
open IslandPortRatioFutureScale ForestOddMask

theorem room {n : ℕ} (h : 2^128≤n) :
    2^(IslandPortRatioRelayTop.top n+2-height n/2)*(5*height n+1)≤2^(height n/3)*3^0 := by
  have size := (bounds h).1
  have pos : 8≤E n := by unfold E;omega
  have v := (bounds h).2.1
  unfold IslandPortRatioDirectCost.ticks at v
  have L : 5*height n+1 ≤ 2^(E n+3) := by
    rw [pow_add,show (2:ℕ)^3=8 by decide]
    omega
  apply (Nat.mul_le_mul_left _ L).trans
  rw [←pow_add,pow_zero,mul_one]
  unfold IslandPortRatioRelayTop.top
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem inj {n t q z x y : ℕ} (h : 2^128≤n) (T : t≤5*height n)
    (X : Landing (2^(stop n)) x z t) (Y : Landing (2^(stop n)) y z t)
    (E : odds x t=q) (F : odds y t=q) (p : x%2^(height n/3)=y%2^(height n/3))
    (v : x≤2^(IslandPortRatioRelayTop.top n)) (w : y≤2^(IslandPortRatioRelayTop.top n))
    (eq : ∀ i<q,code (height n/2) (2^t*z) t q x i=code (height n/2) (2^t*z) t q y i) : x=y := by
  suffices aux : ∀ x y, x<y → Landing (2^(stop n)) x z t → Landing (2^(stop n)) y z t →
      odds x t=q → odds y t=q → x%2^(height n/3)=y%2^(height n/3) →
      y≤2^(IslandPortRatioRelayTop.top n) →
      (∀ i<q,code (height n/2) (2^t*z) t q x i=code (height n/2) (2^t*z) t q y i) → False by
    rcases lt_trichotomy x y with l|l|l
    · exact (aux x y l X Y E F p w eq).elim
    · exact l
    · exact (aux y x l Y X F E p.symm v (fun i I => (eq i I).symm)).elim
  clear X Y E F p v w eq x y
  intro x y l X Y E F p w eq
  have ex := expand x t
  have ey := expand y t
  have base : 3^odds y t*y ≤ 2^t*run y t := OddCharge.ordered y t
  have high := ForestOddHigh.high h le_rfl Y T le_rfl
  rw [X.1,E] at ex
  rw [Y.1,F] at ey base high
  have pos := (Nat.mul_pos (by positivity : 0<3^q) ((Nat.zero_le x).trans_lt l)).trans_le base
  have L : height n/2≤IslandPortRatioRelayTop.top n := by unfold IslandPortRatioRelayTop.top;omega
  have Q := (ForestGateFiber.oddCount y t).trans T
  rw [F] at Q
  obtain ⟨i,I,d,b⟩ := ForestOddBudget.excess L w Q l p (k:=0) (by rw [pow_zero];omega)
    (room h) pos base high (fun i => 3^(q-1-i)*stamp x t i) (fun i => 3^(q-1-i)*stamp y t i) ex ey
  have A := eq i I
  unfold code at A
  rw [if_pos b] at A
  have D := Nat.lt_of_mul_lt_mul_left d
  split at A <;> omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddMaskInj.room, #[`IslandPortRatioFutureScale.bounds]),
      (`ForestOddMaskInj.inj, #[`ForestOddMaskInj.room,`ForestOddBudget.excess,
        `ForestOddRank.expand,`ForestOddHigh.high,`OddCharge.ordered,`ForestGateFiber.oddCount])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddMaskInj
