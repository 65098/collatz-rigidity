import ForestTreeResult

namespace ForestTernarySlice
open ForestGateFamily ForestSharpEdge IslandPortRatioFutureScale

theorem slice {n b c : ℕ} (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    {S : Finset ℕ} (big : 2^(c-(b+33*height n/1000000))<S.card)
    (T Q : ℕ → Coord n → ℕ) (h : ∀ i∈S,∀ j,T i j≤5*height n ∧ Q i j≤5*height n) :
    ∃ A⊆S,2^(c-(b+35*height n/1000000))<A.card ∧
      ∀ i∈A,∀ k∈A,∀ j,T i j=T k j ∧ Q i j=Q k j := by
  let B := E n+3
  have t : 5*height n+1 ≤ 2^B := by
    have u := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at u
    rw [show B=E n+3 from rfl,pow_add,show (2:ℕ)^3=8 by decide]
    omega
  let K := (B+B)*((n+1)*2)
  have size : 1000000*K ≤ height n := by
    unfold K B E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have p : 100000≤n := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf;omega
  let L := 5*height n+1
  let F : ℕ → Coord n → Fin L × Fin L := fun i j =>
    (⟨T i j%L,Nat.mod_lt _ (Nat.succ_pos _)⟩,⟨Q i j%L,Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have bound : Fintype.card (Coord n → Fin L × Fin L) ≤ 2^K := by
    simp only [Coord,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold K
    rw [pow_mul 2 (B+B),pow_add 2 B B]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul t t) _
  have limit := Nat.mul_le_mul_right (2^(c-(b+35*height n/1000000))) bound
  rw [←pow_add] at limit
  obtain ⟨A,u,d,e⟩ := IslandPortRatioFutureSync.pigeon F
    (limit.trans_lt ((Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans_lt big))
  refine ⟨A,u,d,?_⟩
  intro i I k J j
  have eq := congrFun (e i I k J) j
  have read (i) (v : i∈A) : ((F i j).1.val,(F i j).2.val)=(T i j,Q i j) := by
    simp only [F,L,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i (u v) j).1),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i (u v) j).2)]
  apply Prod.mk.inj
  rw [← read i I,← read k J,eq]

open Lean in
run_cmd do
  let n := `ForestTernarySlice.slice
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioFutureSync.pigeon,`Fintype.card_fun,`IslandPortRatioFutureScale.bounds] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestTernarySlice
