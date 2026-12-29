import ResidueBand
namespace ResidueBudget
open Finset Classical NearLanding ResidueLoad ResidueBand SyracuseSmooth
noncomputable section

def Good (c M Q m : ℕ) : Prop :=
  0 < M ∧ 0 < Q ∧ 1 ≤ m ∧
  2*(c:ℝ)*(200/((M:ℝ)*M)+(2*M+2)*(1/(Q:ℝ)+4*err m)) ≤ 1

theorem choose (c : ℕ) (p : 0 < c) :
    ∃ m, Good c (800*c) (8*c*(2*(800*c)+2)) m := by
  let M := 800*c
  let Q := 8*c*(2*M+2)
  have u : 0 < M := by unfold M;positivity
  have q : 0 < Q := by unfold Q;positivity
  obtain ⟨m,g,e⟩ := SyracuseWindow.absorb Q
  change ∃ m, Good c M Q m
  refine ⟨m,u,q,g,?_⟩
  have l : (800:ℝ)*c = M := by exact_mod_cast (rfl : 800*c=M)
  have r : (8:ℝ)*c*(2*M+2) = Q := by exact_mod_cast (rfl : 8*c*(2*M+2)=Q)
  have a : 4*(c:ℝ)*(200/((M:ℝ)*M)) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have h : (1:ℝ) ≤ M := by exact_mod_cast u
    nlinarith only [l,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) M)]
  have b : 8*(c:ℝ)*(2*M+2)*(1/(Q:ℝ)) = 1 := by
    rw [r];field_simp
  have f : 32*(c:ℝ)*(2*M+2)*err m ≤ 1 := by
    rw [show 32*(c:ℝ)*(2*M+2) = 4*Q by rw [←r]; ring]
    have h : 0 ≤ (Q:ℝ)*err m := by unfold err C;positivity
    linarith only [e,h]
  linarith only [a,b,f]

variable {c M Q m n k : ℕ} {A : Family}

theorem extract (p : Bounded A) (lo : k*k+k ≤ n) (d : n ≤ 2*(k*k))
    (v : 0 < k) (g : Good c M Q m)
    (h : ∀ b ∈ cuts n k, 2^b ≤ c*(A b).card) :
    (k:ℝ)+1 ≤ 4*(c:ℝ)*3^m*support A n k M Q m := by
  obtain ⟨u,q,a,e⟩ := g
  have size : ((cuts n k).card:ℝ) = k+1 := by
    exact_mod_cast (show (cuts n k).card = k+1 by unfold cuts;rw [Nat.card_Icc];omega)
  have y : (k:ℝ)+1 ≤ c*total A n k := by
    unfold total
    rw [←size,mul_sum,←mul_one ((cuts n k).card:ℝ),←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro b B
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h b B
  have j : ((band n k M).card:ℝ) ≤ (2*M+2)*((k:ℝ)+1) := by exact_mod_cast width n k M
  have w := estimate p d v u q a
  rw [size] at w
  have t := w.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right j (show 0 ≤ 1/(Q:ℝ)+4*err m by unfold err C;positivity))) le_rfl)
  linarith only [y,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) c),
    mul_le_mul_of_nonneg_right e (show 0 ≤ (k:ℝ)+1 by positivity)]
#print axioms extract
end
end ResidueBudget
