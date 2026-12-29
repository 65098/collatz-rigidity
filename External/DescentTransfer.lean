import LocalDensityGain

namespace DescentTransfer
open Finset Classical GateTest CollatzResearch TriplePath Filter
noncomputable section

theorem step (x t : ℕ) : C^[t] x = orbit x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,orbit,ih]

/-- A weakened input obtained by forgetting the deadlines and second map. -/
def OddInput (D : ℕ) := ∀ N : ℕ,
  ⌊(1 / (D:ℚ)) * N⌋₊ ≤
    ((range N).filter fun x => N < 3*x ∧ Odd x ∧ ∃ t : ℕ, C^[t] x = 1).card

theorem translate {D} (h : OddInput D) : LocalDensityGain.Input D := by
  intro N
  have a := h N
  rw [div_mul_eq_mul_div,one_mul,Nat.floor_div_eq_div] at a
  apply a.trans
  apply card_le_card
  intro x X
  obtain ⟨m,l,o,t,e⟩ := mem_filter.mp X
  rw [step] at e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨m,by omega, (ordinary_iff_shortcut x).mp ⟨t,e⟩⟩,Nat.odd_iff.mp o⟩,l⟩

theorem global {D} (p : 0 < D) (h : OddInput D) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (badPrefix N:ℝ)/N < 1 - 3/(D:ℝ) + ε :=
  LocalDensityGain.upper p (translate h) pos

def CutoffInput := ∀ X B : ℕ,
  (B+1)*((range X).filter fun x => 0 < x ∧ ∀ i : ℕ, B < C^[i] x).card^312 ≤
    (2^41*X)^312

theorem lower {m x : ℕ} (h : ∀ y, 0 < y → y < m → Converges y)
    (p : 0 < x) (e : ¬Converges x) (i : ℕ) : m ≤ C^[i] x := by
  have pos : 0 < C^[i] x := by
    induction i with
    | zero => exact p
    | succ i ih =>
      have j (v : ℕ) (w : 0 < v) : 0 < C v := by unfold C;split <;> omega
      rw [Function.iterate_succ_apply']
      exact j _ ih
  by_contra! l
  have u := (ordinary_iff_shortcut _).mpr (h _ pos l)
  rw [step,←hitOrbit] at u
  exact e ((ordinary_iff_shortcut x).mp u)

set_option exponentiation.threshold 320 in
theorem cutoff (input : CutoffInput) {m : ℕ} (p : 0 < m)
    (h : ∀ y, 0 < y → y < m → Converges y) (X : ℕ) :
    m * (badPrefix X)^312 ≤ (2^41*X)^312 := by
  have a := input X (m-1)
  rw [Nat.sub_add_cancel p] at a
  apply le_trans _ a
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [←CollatzDensity.countPrefix]
  unfold CollatzPredecessorDensity.countBelow Erdos1135.Terras.natCount
  rw [Nat.count_eq_card_filter_range]
  apply card_le_card
  intro x X
  obtain ⟨l,b⟩ := mem_filter.mp X
  obtain ⟨u,v⟩ := (CollatzDensity.badMember x).mp b
  refine mem_filter.mpr ⟨l,u,fun i => ?_⟩
  have := lower h u v i
  omega

set_option exponentiation.threshold 320 in
theorem compatible (input : CutoffInput) {m : ℕ} (p : 0 < m)
    (h : ∀ y, 0 < y → y < m → Converges y) {X c : ℕ}
    (x : 0 < X) (q : X ≤ c * badPrefix X) : m ≤ (2^41*c)^312 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos x 312)
  apply (Nat.mul_le_mul_left m (Nat.pow_le_pow_left q 312)).trans
  rw [mul_pow c,mul_left_comm m]
  apply (Nat.mul_le_mul_left _ (cutoff input p h X)).trans
  rw [←mul_pow,mul_comm c, mul_right_comm, ←mul_pow]
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`DescentTransfer.global, #[`LocalDensityGain.upper,`DescentTransfer.translate]),
    (`DescentTransfer.cutoff, #[`CollatzDensity.countPrefix,`DescentTransfer.lower]),
    (`DescentTransfer.compatible, #[`DescentTransfer.cutoff])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end DescentTransfer
