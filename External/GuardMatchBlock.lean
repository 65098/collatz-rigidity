-- Lean 4.30.0-rc2. Every scale across a common block, arbitrary row-wise schedules.
import GuardMatchRows
namespace GuardMatchBlock
open GuardMatchRows GuardMatchPower GateTest ScaleMatching Filter Classical
noncomputable section

def group (j : ℕ) (n : ℕ → ℕ) (M : ℕ → Finset (ℕ × ℕ)) :=
  ∑ h ∈ rows j, relative (n h) (M h).card

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∀ n : ℕ → ℕ, (∀ h∈rows j, Allowed j (n h)) →
      ∃ M : ℕ → Finset (ℕ × ℕ), (∀ h∈rows j, Labeled h (n h) (M h)) ∧
        b j < W j * group j n M := by
  obtain ⟨C,p,w⟩ := pay
  apply ((GuardMatchRows.often bad (s.mul_left C)).and_eventually w).mono
  rintro j ⟨a,v⟩ n l
  have g : ∀ h, ∃ M, h∈rows j → Labeled h (n h) M ∧
      GuardRunStack.rate StripClockCost.keep h ≤ C*W j*relative (n h) M.card := by
    intro h
    by_cases e : h∈rows j
    · obtain ⟨M,f⟩ := v h e _ (l h e)
      exact ⟨M,fun _ => f⟩
    exact ⟨∅,fun z => (e z).elim⟩
  choose M r using g
  refine ⟨M,fun h e => (r h e).1,?_⟩
  have u := Finset.sum_le_sum (s:=rows j) (fun h e => (r h e).2)
  rw [← Finset.mul_sum,mul_assoc] at u
  exact lt_of_mul_lt_mul_left (a.trans_le u) p.le

theorem power (bad : ∃ x, 0<x ∧ ¬Converges x) (A p : ℝ) (v : 1<p) :
    ∃ᶠ j in atTop, ∀ n, Allowed j n →
      ∃ M : ℕ → Finset (ℕ × ℕ), (∀ h∈rows j, Labeled h n (M h)) ∧
        A/((j:ℝ)+1)^p < W j * group j (fun _ => n) M := by
  have s : Summable (fun j : ℕ => A/((j:ℝ)+1)^p) := by
    simpa [div_eq_mul_inv] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr v)).mul_left A
  exact (forced bad _ s).mono fun _ u n t => u (fun _ => n) (fun _ _ => t)

theorem enough (b : ℕ → ℝ) (s : Summable b)
    (cap : ∀ᶠ j in atTop, ∃ n : ℕ → ℕ, (∀ h∈rows j, Allowed j (n h)) ∧
      ∀ M : ℕ → Finset (ℕ × ℕ), (∀ h∈rows j, Labeled h (n h) (M h)) →
        W j * group j n M ≤ b j) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨j,v,n,a,g⟩ := ((forced ⟨x,p,e⟩ b s).and_eventually cap).exists
  obtain ⟨M,t,l⟩ := v n a
  exact l.not_ge (g M t)
#print axioms forced
#print axioms power
#print axioms enough
end
end GuardMatchBlock
