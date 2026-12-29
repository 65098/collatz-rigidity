import IslandPortRatioQuietChain

namespace ForestColdProduct
open IslandPortRatioQuietChain StripTriStamp Finset

theorem ceil (n : ℕ) {q : ℤ} (p : 0<q) : q.toNat ≤ branches n q * radix n := by
  have a : 0<(radix n:ℤ) := by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)
  have b := Int.emod_add_mul_ediv (q-1) (radix n)
  have c := Int.emod_lt_of_pos (q-1) a
  unfold branches
  zify
  rw [Int.toNat_of_nonneg p.le, Int.toNat_of_nonneg
    (add_nonneg (Int.ediv_nonneg (by omega) a.le) (by decide)),add_mul,one_mul,mul_comm]
  omega

theorem prod {n : ℕ} (D q : ℕ → ℤ) (m : ℕ) (p : ∀ t,0<D t) (s : D 0=1)
    (h : ∀ t<m,0<q t ∧ D (t+1)=D t*q t) :
    (D m).toNat ≤ (∏ t∈range m,branches n (q t)) *
      radix n ^ ((range m).filter fun t => D t<D (t+1)).card := by
  induction m with
  | zero => simp [s]
  | succ m ih =>
    obtain ⟨u,v⟩ := h m (Nat.lt_succ_self m)
    have b := ih (fun t l => h t (Nat.lt_succ_of_lt l))
    rw [prod_range_succ, range_add_one, filter_insert]
    by_cases l : D m < D (m+1)
    · rw [if_pos l,card_insert_of_notMem (by simp),pow_succ,v,Int.toNat_mul (p m).le u.le,
        mul_mul_mul_comm]
      exact Nat.mul_le_mul b (ceil n u)
    · have e : q m=1 := by
        by_contra ne
        have w := mul_lt_mul_of_pos_left (show 1<q m by omega) (p m)
        rw [mul_one,← v] at w
        exact l w
      rw [if_neg l,v,e,mul_one,show branches n 1=1 by simp [branches],mul_one]
      exact b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestColdProduct.ceil, #[`Int.emod_add_mul_ediv,`Int.emod_lt_of_pos]),
      (`ForestColdProduct.prod, #[`ForestColdProduct.ceil,`Finset.prod_range_succ])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestColdProduct
