import ForestReturnPrice

namespace ForestReturnRedundant
open ForestGateFamily ForestOddTight Finset CrossScale Clock24

theorem time {x j a c : ℕ} (lo : 2^(c-1)≤x) (v : run x j≤2^a) :
    c-1 + 19*(odds x j/12) ≤ j+a := by
  have p : 2^(19*(odds x j/12)) ≤ 3^odds x j := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^19≤3^12) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := (Nat.mul_le_mul p lo).trans ((OddCharge.ordered x j).trans (Nat.mul_le_mul_left _ v))
  rw [mul_comm,←pow_add,←pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

theorem clock {n u p : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p) :
    height n/3+19*(p/12) ≤ u+height n/1000 := by
  let c := height n/3+gate n-40*height n/1000000
  have size := (scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have pos : 0<c := by unfold c;omega
  have ex : ∃ x∈W, 2^(c-1)≤x := by
    by_contra! e
    have s : W⊆range (2^(c-1)) := fun x X => mem_range.mpr (e x X)
    have b := card_le_card s
    rw [card_range] at b
    have d := Nat.mul_le_mul_left 2 b
    rw [←pow_succ',Nat.sub_add_cancel pos] at d
    exact B.not_ge d
  obtain ⟨x,X,v⟩ := ex
  have t := ForestReturnRedundant.time (c:=c) v (L x X).1
  rw [(L x X).2] at t
  unfold c at t
  omega

theorem redundant {n u p k d : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k≤p) (early : d<35*height n/100) (lo : height n/10≤k) :
    19*((p-k)/12)+79*height n/1000≤u-d := by
  have size := (StripPoolRates.room h).1
  have clk := clock h B L
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnRedundant.time, #[`OddCharge.ordered,`Nat.pow_le_pow_left]),
      (`ForestReturnRedundant.redundant, #[`ForestReturnRedundant.clock,`StripPoolRates.room]),
      (`ForestReturnRedundant.clock, #[`ForestOddTight.scale,`Finset.card_le_card,`ForestReturnRedundant.time])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReturnRedundant
