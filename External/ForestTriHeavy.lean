import ForestTriTreeJoint

namespace ForestTriHeavy
open ForestGateFamily ForestOddTight Finset IslandPortRatioFutureScale

theorem heavy {n : ℕ} {V : Finset ℕ} (h : 2^128≤n)
    (B : 2^(gate n-183*height n/1000000)<V.card) (f : ℕ→ℕ) :
    ∃ S⊆V,2^(gate n-184*height n/1000000)<S.card ∧ ∀ w∈S,∀ j<height n/5,
      2^(gate n-185*height n/1000000)<3^(j+1)*(V.filter fun v=>f v%3^(j+1)=f w%3^(j+1)).card := by
  let M := 2^(gate n-185*height n/1000000)
  let A := fun j r : ℕ => V.filter fun v => f v%3^(j+1)=r
  let bad := fun j : ℕ => V.filter fun w => 3^(j+1)*(A j (f w%3^(j+1))).card≤M
  have layer (j : ℕ) : (bad j).card≤M := by
    let K := (range (3^(j+1))).filter fun r => 3^(j+1)*(A j r).card≤M
    have sub : bad j⊆K.biUnion (A j) := by
      intro w W
      obtain ⟨a,b⟩ := mem_filter.mp W
      exact mem_biUnion.mpr ⟨f w%3^(j+1),mem_filter.mpr ⟨mem_range.mpr
        (Nat.mod_lt _ (by positivity)),b⟩,mem_filter.mpr ⟨a,rfl⟩⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^(j+1) by positivity)
    apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [mul_sum]
    apply (sum_le_sum (g:=fun _ => M) (fun r R => (mem_filter.mp R).2)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (card_range _).le)
  let U := (range (height n/5)).biUnion bad
  have cap : U.card≤height n/5*M := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (g:=fun _ => M) (fun j _ => layer j)).trans
    rw [sum_const,smul_eq_mul,card_range]
  refine ⟨V \ U,sdiff_subset,?_,?_⟩
  · obtain ⟨size,room,_⟩ := scale h
    have e : 8≤E n := by unfold E;omega
    have cost : U.card≤2^(gate n-184*height n/1000000) := by
      apply cap.trans
      apply (Nat.mul_le_mul_right M (show height n/5≤2^E n by omega)).trans
      unfold M
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
    have d : gate n-184*height n/1000000+1≤gate n-183*height n/1000000 := by
      unfold gate IslandPortRatioRelayTop.top;omega
    have l := (Nat.pow_le_pow_right (by decide : 0<2) d).trans_lt B
    rw [pow_succ] at l
    have := le_card_sdiff (t:=V) (s:=U)
    omega
  intro w W j J
  obtain ⟨v,u⟩ := mem_sdiff.mp W
  exact lt_of_not_ge (fun g => u (mem_biUnion.mpr ⟨j,mem_range.mpr J,mem_filter.mpr ⟨v,g⟩⟩))

open Lean in
run_cmd do
  let n := `ForestTriHeavy.heavy
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`Finset.card_biUnion_le,`Finset.le_card_sdiff] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriHeavy
