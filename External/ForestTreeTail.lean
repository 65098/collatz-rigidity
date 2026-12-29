import ForestTreePrice
import ForestTreeSum

namespace ForestTreeTail
open ForestGateFamily ForestOddTight Finset ForestTreeSum

theorem tail {n : ℕ} {W:Finset ℕ} (h:2^128≤n) (H:∀ q∈W,q<2^gate n) :
    (W.filter fun q=>2000*height n/1000000≤loss W ((gate n+3)/4) q).card≤
      2^(gate n-182*height n/1000000) := by
  let j := (gate n+3)/4
  let b := 2000*height n/1000000
  let A := W.filter fun q=>b≤loss W j q
  have sub : A ⊆ W.image (fun q=>q%16^j) := by
    intro q Q
    have I := (mem_filter.mp Q).1
    refine mem_image.mpr ⟨q,I,Nat.mod_eq_of_lt ((H q I).trans_le ?_)⟩
    rw [show (16:ℕ)=2^4 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  have fee (q) (Q:q∈A) : 16^b*15^(j-b)≤weight W j q := by
    have m : b≤loss W j q := (mem_filter.mp Q).2
    have l : loss W j q ≤ j := by
      unfold loss
      exact (card_filter_le ..).trans (card_range j).le
    unfold weight
    calc
      _ = 16^b*15^(loss W j q-b)*15^(j-loss W j q) := by
        rw [mul_assoc,←pow_add,show loss W j q-b+(j-loss W j q)=j-b by omega]
      _ ≤ 16^b*16^(loss W j q-b)*15^(j-loss W j q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le m]
  apply Nat.le_of_mul_le_mul_right _ (show 0<16^b*15^(j-b) by positivity)
  apply le_trans _ (ForestTreePrice.price h)
  apply le_trans _ (ForestTreeSum.sum W j)
  apply le_trans _ (sum_le_sum_of_subset sub)
  change A.card * _ ≤ _
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fee

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeTail.tail, #[`ForestTreePrice.price,`ForestTreeSum.sum,`Finset.sum_le_sum_of_subset])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeTail
