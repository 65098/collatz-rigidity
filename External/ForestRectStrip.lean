import ForestRectSpectrum

namespace ForestRectStrip
open ForestRectSpectrum ForestDeltaError FloorVisits Clock24 CrossScale Finset

def allowed (t p : ℕ) := (spec (t-1) p).filter fun v => 3*v≤(2:ℤ)^t*p

theorem strip {a x t p b : ℕ} (T : 0<t) (L : Landing (2^a) x b t) (O : odds x t=p) :
    err x t p∈allowed t p := by
  obtain ⟨r,q⟩ := ForestSlotEnd.strip T L.1 L.2.1 (L.2.2 (t-1) (by omega)) O
  apply mem_filter.mpr
  · constructor
    · have e : err x t p=err x (t-1) p := by
        unfold err
        rw [L.1,r,Nat.cast_mul,Nat.cast_ofNat,←mul_assoc,←pow_succ,Nat.sub_add_cancel T]
      rw [e]
      exact ForestRectSpectrum.hit q
    have v : (3:ℤ)*(2^t*(b:ℤ))≤3*(3^p*(x:ℤ))+2^t*(p:ℤ) := by
      exact_mod_cast ForestPairLine.line L O
    unfold err
    rw [L.1,mul_sub]
    omega

theorem size (t p : ℕ) : (allowed t p).card≤(t-1).choose p :=
  (card_filter_le ..).trans_eq (ForestRectSpectrum.size (t-1) p)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectStrip.strip, #[`ForestSlotEnd.strip,`ForestRectSpectrum.hit,`ForestPairLine.line]),
      (`ForestRectStrip.size, #[`ForestRectSpectrum.size,`Finset.card_filter_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectStrip
