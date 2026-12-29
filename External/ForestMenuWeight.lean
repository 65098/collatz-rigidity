import IslandPortMenuHits
import StripHarmonic

namespace ForestMenuWeight
open IslandPortMultiAnchor StripStopping Classical
noncomputable section

def visits (S : ℕ → Finset ℕ) (j y W B : ℕ) (Y : StripAnchor.Table) :=
  (Finset.range j).filter fun k =>
    (W*B)^5≤k ∧ y%2^(k+1)∈S k ∧ hit Y W (k+1) y

theorem bound {S : ℕ → Finset ℕ} (p : StripHarmonic.large S)
    {C : ℕ → ℕ → ℕ → Finset ℕ} {Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table}
    {j y W d c : ℕ} (f : y<2^(j+1)) (v : y∉IslandPortMenuPool.loss C Z j)
    (w : 96≤W) (b : j≤W^8) (q : 0<d) (m : c∈C j W d) {B : ℕ} (bp : 0<B) :
    (B:ℝ)*(∑ k∈visits S j y W B (Z j W d c), 1/fee k (y%2^(k+1))) ≤ (d:ℝ) := by
  let U := visits S j y W B (Z j W d c)
  let F := fun a => U.filter (fun k => k%W=a)
  have pos : 0<W := by omega
  have action (a : ℕ) : (F a).card ≤ d := by
    have r : sep W (F a) := by
      intro t ht u hu l
      have e := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm
      have g := Nat.mod_add_div t W
      rw [e] at g
      have h := Nat.mod_add_div u W
      have lt : t/W < u/W := by
        by_contra! z
        have := Nat.mul_le_mul_left W z
        omega
      have n := Nat.mul_le_mul_left W lt
      rw [Nat.mul_succ] at n
      omega
    have s : ∀ k∈F a, W≤k ∧ k≤j := by
      intro k e
      obtain ⟨i,g,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp e).1
      exact ⟨(show W≤W^5 by simpa using Nat.pow_le_pow_right pos (by decide : 1≤5)).trans ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right W bp) 5).trans g),
        (Finset.mem_range.mp i).le⟩
    have z := IslandPortMenuHits.fewer f v w b s r q m
    rw [Finset.filter_true_of_mem (fun k e => (Finset.mem_filter.mp
      (Finset.mem_filter.mp e).1).2.2.2)] at z
    exact z.le
  have n : U.card ≤ W*d := by
    calc
      U.card = ∑ a∈Finset.range W, (F a).card :=
        Finset.card_eq_sum_card_fiberwise (f:=fun k => k%W)
          (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k pos))
      _ ≤ (Finset.range W).card • d := Finset.sum_le_card_nsmul _ _ _ (fun a _ => action a)
      _ = _ := by simp
  have pw : (0:ℝ)<W := by exact_mod_cast pos
  have pb : (0:ℝ)<B := by exact_mod_cast bp
  rw [mul_comm,← le_div_iff₀ pb]
  apply (Finset.sum_le_card_nsmul U _ (1/((W*B:ℕ):ℝ)) (fun k e => ?_)).trans
  · rw [nsmul_eq_mul,← mul_div_assoc,mul_one,Nat.cast_mul,← div_div,
      div_le_div_iff_of_pos_right pb,div_le_iff₀ pw,mul_comm]
    exact_mod_cast n
  obtain ⟨_,l,t,_⟩ := Finset.mem_filter.mp e
  have g := l.trans_lt (p _ _ t)
  have le : W*B≤StripWidths.gap k (y%2^(k+1))+1 :=
    le_of_not_gt fun z => g.not_ge (Nat.pow_le_pow_left z.le 5)
  apply one_div_le_one_div_of_le (show (0:ℝ)<↑(W*B) by positivity)
  unfold fee
  rw [add_comm]
  exact_mod_cast le

end
open Lean in
run_cmd do
  let n := `ForestMenuWeight.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`IslandPortMenuHits.fewer, `Finset.card_eq_sum_card_fiberwise] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMenuWeight
