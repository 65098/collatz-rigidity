import ForestReturnRedundant

namespace ForestReturnSlack
open ForestGateFamily ForestOddTight Finset CrossScale Clock24

theorem slack {n u p k d : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k≤p) (early : d<35*height n/100) (lo : height n/10≤k) :
    3^(p-k)*2^(13*height n/100)≤2^(u-d) := by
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
  have bound : 3^p*2^(c-1) ≤ 2^(u+gate n) := by
    rw [pow_add,←(L x X).2]
    exact (Nat.mul_le_mul_left _ v).trans ((OddCharge.ordered x u).trans (Nat.mul_le_mul_left _ (L x X).1))
  have f : 2^(19*(k/12))≤3^k := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (show 2^19≤(3:ℕ)^12 by decide) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have clk := ForestReturnRedundant.clock h B L
  have ud : d≤u := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (d+gate n))
  rw [mul_assoc,←pow_add,←pow_add,←add_assoc (u-d),Nat.sub_add_cancel ud]
  apply le_trans _ bound
  rw [show 3^p=3^(p-k)*3^k by rw [←pow_add,Nat.sub_add_cancel K],mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_right _ f)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold c;omega)

theorem witness {n u p k d : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k<p) (early : d<35*height n/100) (lo : height n/10≤k) :
    let M := 2^(13*height n/100)+1
    2^(8*height n/100)<M ∧ 3^(p-k)*(M-1)≤2^(u-d)*(p-k) := by
  constructor
  · exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (slack h B L K.le early lo).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt K))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnSlack.slack, #[`ForestReturnRedundant.clock,`ForestOddTight.scale,
        `OddCharge.ordered,`Nat.pow_le_pow_left]),
      (`ForestReturnSlack.witness, #[`ForestReturnSlack.slack,`Nat.le_mul_of_pos_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReturnSlack
