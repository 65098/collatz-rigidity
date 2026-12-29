import FloorAtoms
import ShellFloor

/-! Count all occupied least representatives, uniformly over finite shell subsets. -/
namespace ShellClass
open Finset Filter Topology FloorCanonical FloorLaw CrossScale Q3ShellCount ShellSharp
open scoped Classical
noncomputable section
variable {h b : ℕ} {B : Finset ℕ}

theorem minimum (p : 0<mass b) : ∀ j, b ≤ run b j := by
  obtain ⟨o,e⟩ := (support b).mp p
  intro j
  exact e.ge.trans ((spec o).2.2 (run b j) (GateTest.pos b j o) ⟨j,0,rfl⟩)

theorem odd (p : 0<mass b) : b%2=1 := by
  have t : b ≤ T b := minimum p 1
  have z := ((support b).mp p).1
  unfold T at t
  split at t <;> omega

theorem size (s : B ⊆ box h) (q : ∀ b ∈ B, 0<mass b) :
    (B.card:ℝ) ≤ 4*rate^h := by
  have z := ShellFloor.shell (L:=h+1) (by omega) s (by
    intro b hb
    exact ⟨b,minimum (q b hb),odd (q b hb),0,by simp [ShellSlope.fast,RecordEncode.word],rfl⟩)
  have w : ShellSlope.width (h+1) h ≤ 2 := by
    unfold ShellSlope.width
    have t := (Nat.div_lt_iff_lt_mul (by omega : 0 < h+1)).mpr
      (show h+(h+1)-1<2*(h+1) by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) (show (h+(h+1)-1)/(h+1) ≤ 1 by omega)
  apply z.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg rate_pos.le _)
  have q : (ShellSlope.width (h+1) h:ℝ) ≤ 2 := by exact_mod_cast w
  linarith

theorem finite (S : Finset ℕ) : ∑ b ∈ S, mass b = density (fun x => least x ∈ S) := by
  have p := tendsto_finset_sum S (f:=fun b k => μ k b) (fun b _ => point b)
  simp_rw [FloorLaw.finite] at p
  exact tendsto_nhds_unique p (subset_law (fun y => y ∈ S))

#print axioms size
#print axioms finite
end
end ShellClass
