import ForestTriTreePrice
import ForestTriTreeSum

namespace ForestTriTreeTail
open ForestGateFamily ForestOddTight Finset ForestTriTreeSum ForestTriTreePrice

theorem tail {n : ℕ} {W:Finset ℕ} (h:2^128≤n) (H:∀ q∈W,q<2^gate n) :
    (W.filter fun q=>400*height n/1000000≤loss W (depth n) q).card≤
      2^(gate n-184*height n/1000000) := by
  let j := depth n
  let b := 400*height n/1000000
  let A := W.filter fun q=>b≤loss W j q
  have sub : A ⊆ W.image (fun q=>q%3^j) := by
    intro q Q
    have I := (mem_filter.mp Q).1
    refine mem_image.mpr ⟨q,I,Nat.mod_eq_of_lt ((H q I).trans_le ?_)⟩
    exact (bounds n).1.le
  have fee (q) (Q:q∈A) : 3^b*2^(j-b)≤weight W j q := by
    have m : b≤loss W j q := (mem_filter.mp Q).2
    have l : loss W j q ≤ j := by
      unfold loss
      exact (card_filter_le ..).trans (card_range j).le
    unfold weight
    calc
      _ = 3^b*2^(loss W j q-b)*2^(j-loss W j q) := by
        rw [mul_assoc,←pow_add,show loss W j q-b+(j-loss W j q)=j-b by omega]
      _ ≤ 3^b*3^(loss W j q-b)*2^(j-loss W j q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le m]
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^b*2^(j-b) by positivity)
  apply le_trans _ (ForestTriTreePrice.price h)
  apply le_trans _ (ForestTriTreeSum.sum W j)
  apply le_trans _ (sum_le_sum_of_subset sub)
  change A.card * _ ≤ _
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fee

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTreeTail.tail, #[`ForestTriTreePrice.price,`ForestTriTreeSum.sum,`Finset.sum_le_sum_of_subset])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTreeTail
