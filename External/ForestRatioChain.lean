import ForestRatioStep
import ForestRatioFiber
namespace ForestRatioChain
open Finset
def branches (R P v : ℕ) := (2*v-2)/(R*P)+1
inductive Chain (S : Finset ℕ) (X : ℕ → ℤ) (R H : ℕ) : ℕ → ℕ → Prop
  | stop (P : ℕ) : Chain S X R H P (H/(R*P)+1)
  | step {P v K : ℕ} (u : ℤ) (Y : ℕ → ℤ) (pos : 0<v) (link : P∣v)
      (cop : IsCoprime u (v:ℤ)) (g : ∀ i∈S,(R:ℤ)∣Y i)
      (e : ∀ i∈S, |(v:ℤ)*Y i-u*X i|<v) (tail : Chain S X R H v K) :
      Chain S X R H P (branches R P v*K)
variable {S : Finset ℕ} {X : ℕ → ℤ} {R H P K : ℕ}
theorem bound (c : Chain S X R H P K) (a : 0<R)
    (g : ∀ i∈S,(R:ℤ)∣X i)
    (h : ∀ i∈S,∀ j∈S,i≠j → X i≠X j ∧ |X i-X j|≤(H:ℤ)) :
    ∀ T⊆S,0<P → (∀ i∈T,∀ j∈T,((R*P:ℕ):ℤ)∣X i-X j) → T.card≤K := by
  classical
  induction c with
  | stop P =>
    intro T sub b t
    rcases T.eq_empty_or_nonempty with e|⟨j,J⟩
    · simp [e]
    exact ForestJumpFiber.cap T X (X j) (Nat.mul_pos a b) (fun i I => t i I j J)
      (fun i I k L => h i (sub I) k (sub L))
  | @step P v K u Y pos link cop r e tail ih =>
    intro T sub b t
    let F := fun i => (v:ℤ)*Y i-u*X i
    have m : (T.image F).card≤branches R P v := by
      simpa [branches,F] using ForestRatioStep.step T X Y u v R P (Nat.mul_pos a b)
        (by exact_mod_cast pos) (by exact_mod_cast link) t
        (fun i I => r i (sub I)) (fun i I => e i (sub I))
    apply le_trans _ (Nat.mul_le_mul_right K m)
    apply ForestRatioFiber.cover
    intro z _
    apply ih _ ((filter_subset ..).trans sub) pos
    intro i I j J
    obtain ⟨A,B⟩ := mem_filter.mp I
    obtain ⟨C,D⟩ := mem_filter.mp J
    rw [Nat.cast_mul]
    exact ForestRatioFiber.refineMod cop (g i (sub A)) (g j (sub C)) (r i (sub A))
      (r j (sub C)) (B.trans D.symm)

theorem total (c : Chain S X R H 1 K) (a : 0<R) (g : ∀ i∈S,(R:ℤ)∣X i)
    (h : ∀ i∈S,∀ j∈S,i≠j → X i≠X j ∧ |X i-X j|≤(H:ℤ)) : S.card≤K :=
  bound c a g h S Subset.rfl (by decide) fun i I j J => by
    rw [mul_one]; exact dvd_sub (g i I) (g j J)

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestRatioChain.bound, #[`ForestJumpFiber.cap, `ForestRatioStep.step,
        `ForestRatioFiber.cover, `ForestRatioFiber.refineMod]),
      (`ForestRatioChain.total, #[`ForestRatioChain.bound, `dvd_sub])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRatioChain
