import IslandPortWeightActual

namespace ForestWeightDrop
open StripMeetFan StripPostClock IslandPortMenuFee CrossScale Clock24 Classical
open IslandPortWeightCore IslandPortRealMenu IslandPortWeightActual

variable (S : Pool)

theorem portion {B W k r d t a : ℕ}
    (l : Fit S) (w : 384≤W) (b : B+W≤W^8+1) (broad : W^8+1<2^bits W)
    (s : k+1≤B) (e : (d,t,a)∈keys W) :
    let F := fan S B W r (r%2^(k+1)) (d,t,a)
    (∑ x∈F.filter (fun x => Safe (limit W^2) x d), freq (core S) B W r x) * limit W
      ≤ 6*sumAt S (core S) B W r (r%2^(k+1)) (d,t,a) := by
  intro F
  let U := F.filter fun x => Safe (limit W^2) x d
  let T := sumAt S (core S) B W r (r%2^(k+1)) (d,t,a)
  have h : ∀ x∈F, run x d=run (r%2^(k+1)) t ∧ odds x d=a :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have z : d<limit W := Finset.mem_range.mp (Finset.mem_product.mp e).1
  have u : U.card≤6*limit W^3 := by
    apply (IslandPortFanDrop.bound h).trans
    nlinarith only [Nat.mul_le_mul_right (limit W^2) z.le,
      Nat.one_le_pow 3 (limit W) (by omega)]
  have v : P W*(∑ x∈U,freq (core S) B W r x) ≤ U.card*T := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_card_nsmul _ _ T _).trans_eq (smul_eq_mul ..)
    exact fun x hx => point S l w b broad s e (Finset.mem_filter.mp hx).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<limit W^3 by unfold limit; positivity)
  rw [mul_comm _ (limit W),← mul_assoc,← pow_succ,
    show limit W^(3+1)=P W by unfold limit P;rw [← pow_mul,mul_comm],
    ← mul_assoc,mul_comm (limit W^3) 6]
  exact v.trans (Nat.mul_le_mul_right _ u)

open Lean in
run_cmd do
  let n := `ForestWeightDrop.portion
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortWeightActual.point, `IslandPortFanDrop.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestWeightDrop
