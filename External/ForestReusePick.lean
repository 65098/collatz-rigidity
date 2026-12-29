import ForestTriGroup

namespace ForestReusePick
open ForestGateFamily ForestOddTight Finset IslandPortRatioFutureScale

theorem pick {n:ℕ} {K:Finset ℕ} (h:2^128≤n)
    (B:2^(gate n-186*height n/1000000)<K.card) (j g:ℕ→ℕ)
    (H:∀ q∈K,j q<height n/5 ∧ g q<3^(j q+1)) :
    ∃ U⊆K,2^(14*height n/100)<U.card ∧ ∀ q∈U,∀ v∈U,j q=j v ∧ g q=g v := by
  classical
  let α := Fin (5*height n+1) × Fin (3^(height n/5))
  let F : ℕ→α := fun q => if Q : q∈K then
    (⟨j q,by have := (H q Q).1;omega⟩,
     ⟨g q,(H q Q).2.trans_le (Nat.pow_le_pow_right (by decide) (H q Q).1)⟩)
    else (⟨0,by omega⟩,⟨0,by positivity⟩)
  obtain ⟨a,b,_⟩ := scale h
  have size := (StripPoolRates.room h).1
  have cost : 3^(height n/5)≤2^(100*(height n/5/63+1)) := by
    apply le_trans (Nat.pow_le_pow_right (n:=3) (by decide)
      (show height n/5≤63*(height n/5/63+1) by omega))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have fee : Fintype.card α*2^(14*height n/100)<K.card := by
    unfold α
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    apply lt_of_le_of_lt _ B
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul b cost)).trans
    rw [←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold gate IslandPortRatioRelayTop.top
    omega
  obtain ⟨U,S,G,R⟩ := IslandPortRatioFutureSync.pigeon F fee
  refine ⟨U,S,G,?_⟩
  intro q Q v V
  have e := R q Q v V
  simp only [F,dif_pos (S Q),dif_pos (S V)] at e
  exact ⟨congrArg (fun w : α => w.1.val) e,congrArg (fun w : α => w.2.val) e⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReusePick.pick, #[`ForestOddTight.scale,`IslandPortRatioFutureSync.pigeon,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReusePick
