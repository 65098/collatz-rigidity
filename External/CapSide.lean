import CapSix
import RecordEncode
import UnitEntry
import UnitUniform

/-! A nonzero side contribution at every odd return and every positive depth. -/
namespace CapSide
open Finset Q1Retention UnitUniform UnitEntry PeriodMoment PeriodSpine RecordEncode

theorem unit {z : ℕ} (a : z%2=1) : ¬ 3 ∣ S z := by
  intro h
  have d := dvd_mul_of_dvd_right h (2^digit z)
  rw [(digit_spec a).2] at d
  omega

theorem incoming {z : ℕ} (a : z%2=1) (j : ℕ) :
    3*eta/(64*(S z:ℝ)) ≤ v (j+1) (S z) - w z * v j z := by
  have o : S z%2=1 := oddIter (by omega) a 1
  obtain ⟨e,⟨_,l,p,b,u,s,t,_⟩,ne⟩ := CapSix.avoid o (unit a) z
  let r := CapSix.root (S z) e
  have eq : digit r = e := by
    have q := (digit_spec b).2
    rw [s,←t] at q
    exact Nat.pow_right_injective (by decide : 1<2) (Nat.eq_of_mul_eq_mul_right (by omega : 0<S z) q)
  have rt : 3*eta/(64*(S z:ℝ)) ≤ w r * v j r := by
    have pr : 0 < (S z:ℝ) := by exact_mod_cast (show 0<S z by omega)
    have m := UnitUniform.floor j r (by omega)
    have k : (2:ℝ)^digit r ≤ 64 := by
      rw [eq]
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l).trans (by norm_num)
    rw [v,show w r * (StreamEdge.rho j r / r) =
      w r / r * StreamEdge.rho j r by ring,ratio b,s]
    calc
      _ = 3/(64:ℝ)/S z * eta := by ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) k) pr.le) m
        eta_pos.le (by positivity)
  have q := Q3FiniteTree.row j (S z) {r,z} (by
    intro y hy
    have h : y%2=1 ∧ S y=S z := by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact ⟨b,s⟩
      · exact ⟨a,rfl⟩
    exact ⟨h.1,h.2 ▸ (strip 0 (CrossScale.T y)).2,by rw [od _ o,h.2]⟩)
  rw [sum_insert (by simpa using ne),sum_singleton] at q
  exact rt.trans (le_sub_iff_add_le.mpr q)

theorem lower {x : ℕ} (o : x%2=1) (i j : ℕ) :
    3*eta/(64*(S^[i+1] x:ℝ)) ≤ f x (i+1) (j+1) := by
  rw [f,Function.iterate_succ_apply']
  exact incoming (oddIter (by omega) o i) j

#print axioms incoming
#print axioms lower
end CapSide
