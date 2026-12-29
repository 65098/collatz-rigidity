import UnitPacking

/-! Independent depth choices imply summability of the row suprema. -/
namespace UnitPacking
open Finset
noncomputable section

def peak (f : ℕ → ℕ → ℝ) (i : ℕ) := sSup (f i '' Set.Ici 2)

variable {f : ℕ → ℕ → ℝ} {s d : ℝ} {I : Finset ℕ}

theorem peak_sum {b : ℝ}
    (bound : ∀ j : ℕ → ℕ, (∀ i ∈ I, 2 ≤ j i) → ∑ i ∈ I, f i (j i) ≤ b) :
    ∑ i ∈ I, peak f i ≤ b := by
  induction I using Finset.induction_on generalizing b with
  | empty => exact bound (fun _ => 2) (by simp)
  | @insert i I hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    unfold peak
    refine csSup_le ?_ ?_
    · exact ⟨f i 2,2,Set.mem_Ici.mpr le_rfl,rfl⟩
    rintro _ ⟨k,hk,rfl⟩
    rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
    apply ih
    intro j h
    let g := fun t => if t=i then k else j t
    have p : ∀ t ∈ insert i I, 2 ≤ g t := by
      intro t ht
      unfold g
      split
      · exact hk
      · rename_i ne
        exact h t ((mem_insert.mp ht).resolve_left ne)
    have e := bound g p
    rw [sum_insert hi,show g i = k by simp [g],add_comm] at e
    rw [le_sub_iff_add_le]
    have t : ∑ z ∈ I, f z (g z) = ∑ z ∈ I, f z (j z) := by
      refine sum_congr rfl ?_
      intro z hz
      simp [g,show z≠i by rintro rfl; contradiction]
    rwa [t] at e


theorem summable (p : 0<s) (t : 0<d) (a : ∀ i j, 0 ≤ f i j)
    (c : ∀ i, ∀ k ≥ 2, ∀ r, d * f i k ≤ f i (k+r))
    (b : ∀ I, Budget s I f) :
    Summable (peak f) ∧ (∑' i, peak f i) ≤ 1/(s*d) ∧
      ∀ i, ∀ k ≥ 2, f i k ≤ peak f i := by
  have bound (A : Finset ℕ) (j : ℕ → ℕ) (l : ∀ i ∈ A, 2 ≤ j i) :
      ∑ i ∈ A, f i (j i) ≤ 1/(s*d) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact rectangle p (fun i _ => a i) (fun i _ => c i) (b A) j l
  have major (i k : ℕ) (hk : 2 ≤ k) : f i k ≤ peak f i := by
    refine le_csSup ?_ ⟨k,hk,rfl⟩
    refine ⟨1/(s*d),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    simpa using bound {i} (fun _ => j) (fun _ _ => hj)
  have h : 0 ≤ peak f := fun i => (a i 2).trans (major i 2 le_rfl)
  exact ⟨summable_of_sum_le h (fun A => peak_sum (bound A)),
    Real.tsum_le_of_sum_le h (fun A => peak_sum (bound A)),major⟩

#print axioms peak_sum
#print axioms summable
end
end UnitPacking

