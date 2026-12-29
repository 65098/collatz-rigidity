import ForestTreeJoint

namespace ForestTriLength
open ForestGateFamily ForestOddTight Clock24 CrossScale

theorem length {n x k s l:ℕ} {A:Finset ℕ} (h:2^128≤n)
    (B:2^(gate n-89*height n/1000000)<A.card) (S:53*height n/100≤s)
    (G:∀ q∈A,q<2^gate n ∧ odds (x+3^k*q) s=l) : height n/5≤l := by
  obtain ⟨b,I,_,O⟩ := ForestRangeRich.rich (Q:=id) h B (fun _ _ _ _ eq => eq)
    (fun q Q => (G q Q).1) x k
  simp only [id] at O
  have size := (StripPoolRates.room h).1
  have e := ChargeLanding.splitOdds (x+3^k*b) (45*height n/100) (s-45*height n/100)
  rw [Nat.add_sub_of_le (by omega),(G b I).2] at e
  omega

theorem cut {x t j:ℕ} (J:j<odds x t) :
    ∃ i≤t,0<odds x i ∧ odds (run x i) (t-i)=j := by
  have ex : ∃ i, odds x t-j ≤ odds x i := ⟨t,Nat.sub_le ..⟩
  have a := Nat.find_spec ex
  have b := Nat.find_min' ex (show odds x t-j≤odds x t from Nat.sub_le ..)
  have c : odds x (Nat.find ex) = odds x t-j := by
    cases e : Nat.find ex with
    | zero => rw [e,odds] at a;omega
    | succ i =>
      have d := Nat.find_min ex (show i<Nat.find ex by omega)
      rw [e,odds] at a
      rw [odds]
      omega
  refine ⟨Nat.find ex,b,by omega,?_⟩
  have d := ChargeLanding.splitOdds x (Nat.find ex) (t-Nat.find ex)
  rw [Nat.add_sub_of_le b] at d
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriLength.length, #[`ForestRangeRich.rich,`ChargeLanding.splitOdds]),
      (`ForestTriLength.cut, #[`Nat.find_min,`ChargeLanding.splitOdds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriLength
