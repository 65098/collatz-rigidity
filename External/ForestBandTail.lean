import ForestWaitResult

namespace ForestBandTail
open ForestGateFamily ForestOddTight Clock24 CrossScale Finset

def Bad (n : ℕ) := (range (2^(gate n+45*height n/1000000)+1)).filter fun x =>
  ∀ i≤height n/50,2^gate n <run x i

theorem tail {n : ℕ} (h : 2^128≤n) :
    (Bad n).card ≤ 2^(gate n-100*height n/1000000) := by
  let j := height n/50
  let c := gate n+45*height n/1000000
  have sc := (scale h).1
  have ep : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
  have a : 1000000≤j := by unfold j;omega
  have g : j≤gate n := by unfold j gate IslandPortRatioRelayTop.top;omega
  let S := (range (2^j)).filter fun x=>57*j<100*odds x j
  have small : S.card≤2^(987*j/1000) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<7^j)
    calc
      _ = ∑ _i∈S,7^j := by simp
      _ ≤ ∑ i∈S,2^(987*j/1000)*(4^odds i j*3^(j-odds i j)) := by
        apply sum_le_sum
        intro i I
        exact (ForestOddsPrice.price a (ForestGateFiber.oddCount ..) (mem_filter.mp I).2).le
      _ ≤ _ := by
        rw [←mul_sum,←ForestOddsWeight.weight]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (show S⊆range (2^j) from filter_subset ..))
  have large (x) (X:x∈Bad n) : 57*j<100*odds x j := by
    obtain ⟨M,F⟩ := mem_filter.mp X
    have v : x≤2^c := Nat.le_of_lt_succ (mem_range.mp M)
    by_contra! q
    have high : GuardDualFuture.High 1 x j := by
      intro i l
      rw [one_mul]
      exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) g)).le.trans (F i l.le).le
    have t := GuardDualFuture.loss (le_refl 1) high
    rw [one_mul] at t
    let k := odds x j/41+1
    have r : 3^odds x j ≤ 2^(65*k) := by
      calc
        _ ≤ 3^(41*k) := Nat.pow_le_pow_right (by decide) (by unfold k;omega)
        _ ≤ _ := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) _
    apply (F j le_rfl).not_ge
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
    apply t.trans
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul r v)).trans
    rw [←pow_add,←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k c;unfold j at *;omega)
  have cap : (Bad n).card≤(S ×ˢ range (2^(c+1-j))).card := by
    apply card_le_card_of_injOn (fun x => (x%2^j,x/2^j))
    · intro x X
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩,
        mem_range.mpr ?_⟩
      · have e := (ForestMixedPrefix.prefix (x:=x%2^j) (y:=x) (r:=j) (Nat.mod_mod ..) j le_rfl).1
        change 57*j<100*odds (x%2^j) j
        rw [e]
        exact large x X
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add,Nat.sub_add_cancel (by unfold c;omega : j≤c+1)]
        have v : x≤2^c := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp X).1)
        exact v.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    intro x _ y _ eq
    obtain ⟨d,b⟩ := Prod.mk.inj eq
    simpa only [d,b,Nat.mod_add_div] using (Nat.mod_add_div x (2^j)).symm
  rw [card_product,card_range] at cap
  apply cap.trans
  apply (Nat.mul_le_mul_right _ small).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold c;unfold j at *;omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBandTail.tail, #[`GuardDualFuture.loss,`ForestOddsWeight.weight,`ForestOddsPrice.price])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBandTail
