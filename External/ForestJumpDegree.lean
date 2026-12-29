import ForestJumpMixed
import ForestJumpFiber
namespace ForestJumpDegree
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJumpBox ForestJumpMixed
open ForestPoolPairs GuardLinkPoolPhase ForestGateFamily StripPoolBlind StripPoolSample
open ForestHiddenPrefix IslandPortRatioFineJoint Finset Classical
noncomputable section
variable {n k w d O T : ℕ} {f : ℕ → Sample n} {E W : Finset ℕ}
theorem degree (c : Complex f E W k) {r : ℕ → ℕ → ℕ} (g : ∀ z∈W, RowsAt f z E (r z))
    {a y : ℕ} (u : a∈E) (p : real (F f a)) (v : y∈W) (l : 3*w≤d)
    {i j z : Arm n} (b : Box (F f a) O T w i) (s : Box (F f a) O T w j)
    (t : Box (F f a) O T w z) {A : Finset ℕ} (h : A⊆W) (ne : y∉A)
    (m : ∀ x∈A, ∃ q∈E, rule (F f a) (F f q) (r x a) (r y a) (r x q) (r y q) d ∧
      ∀ e∈({i,j,z} : Finset (Arm n)),
        changeAt (F f a) (F f q) (r x a) (r y a) (r x q) (r y q) e.1 e.2) :
    A.card ≤ 2^(height n-k)/fee (F f a) i j z := by
  let V := fun x => (value (F f a) i.1 i.2 (r x a):ℤ)
  have pos : 0<fee (F f a) i j z := by unfold fee StripTriStamp.radix;positivity
  have sub : insert y A ⊆ W := insert_subset v h
  have H := ForestJumpFiber.cap (insert y A) V (V y) (H:=2^(height n-k)) pos
  rw [card_insert_of_notMem ne] at H
  apply Nat.le_of_succ_le_succ
  apply H
  · intro x e
    rcases mem_insert.mp e with rfl|o
    · simp
    obtain ⟨q,_,R,B⟩ := m x o
    exact multiple p ((g x (h o)).1 a u).1 ((g y v).1 a u).1 R l b s t
      (B i (by simp)) (B j (by simp)) (B z (by simp))
  intro x X y Y N
  have e := ForestJumpSize.bound c g u (sub X) (sub Y) N i.1 i.2
  exact ⟨sub_ne_zero.mp e.1,by push_cast;exact e.2⟩
end
open Lean in
run_cmd do
  let n := `ForestJumpDegree.degree
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestJumpFiber.cap, `ForestJumpMixed.multiple, `ForestJumpSize.bound, `Finset.card_insert_of_notMem] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJumpDegree
