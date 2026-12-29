import HarmonicThin
import HarmonicLower

/-! Under failure of convergence the obstruction occurs at every
sufficiently large horizon, with at most one eleventh as many endpoints. -/
namespace HarmonicThin
open Filter Finset Q1Retention HarmonicLower UnitUniform
noncomputable section

theorem obstruction (g : ¬ ∀ x, 0<x → GateTest.Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ b ∈ A, b%2=1 ∧ b<2^n) ∧ 1 ∉ A.image (S^[n]) ∧
      (A.image (S^[n])).card ≤ n/11 ∧ ε*n < ∑ b ∈ A, 1/(b:ℝ) := by
  obtain ⟨z,o,u,d,h⟩ := extract g
  have p : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have q := eta_pos
  obtain ⟨M,t⟩ := eventually_atTop.mp (escape o u d h)
  refine ⟨eta/(44*z),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (11*M+22)] with n l
  obtain ⟨A,a,b,c,e⟩ := t (n/11) (by omega) n (by omega)
  refine ⟨A,fun x hx => ⟨(a x hx).1,(a x hx).2.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))⟩,e,c,?_⟩
  apply lt_of_lt_of_le _ b
  have w : (n:ℝ)<22*(n/11:ℕ) := by exact_mod_cast (show n<22*(n/11) by omega)
  field_simp
  linarith only [w]

theorem sufficient (t : Thin) : ∀ x, 0<x → GateTest.Converges x := by
  by_contra g
  obtain ⟨e,p,h⟩ := obstruction g
  obtain ⟨n,⟨A,b,u,c,v⟩,l⟩ := (h.and (t e p)).exists
  exact v.not_ge (l A b u (by omega))

#print axioms obstruction
#print axioms sufficient
end
end HarmonicThin

