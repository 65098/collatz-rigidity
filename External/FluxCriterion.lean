import FluxTrim
namespace FluxCriterion
open Finset Classical NearLanding NearSites LandingFlux FluxFloor FluxTrim SyracuseSmooth
noncomputable section
variable {n k H b D c : ℕ}

theorem choose (c : ℕ) (p : 0 < c) : ∃ D m : ℕ, 1 ≤ m ∧ 96*3^m ≤ D ∧
    2*(c:ℝ)*(1/(D:ℝ)+192*err m) ≤ 1 := by
  obtain ⟨m,g,e⟩ := SyracuseWindow.absorb c
  let D := 96*3^m+4*c
  refine ⟨D,m,g,Nat.le_add_right ..,?_⟩
  have a : 4*(c:ℝ) ≤ D := by exact_mod_cast (Nat.le_add_left (4*c) (96*3^m))
  have t : (0:ℝ) < D := by unfold D;positivity
  have u : 4*(c:ℝ)*(1/(D:ℝ)) ≤ 1 := by rwa [←mul_div_assoc,div_le_iff₀ t,mul_one,one_mul]
  linarith only [u,e]

theorem extract {m : ℕ} (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (g : 1 ≤ m)
    (a : 96*3^m ≤ D) (e : 2*(c:ℝ)*(1/(D:ℝ)+192*err m) ≤ 1)
    (f : (20*(k:ℝ)+1)*2^b ≤ c*total n k H b) :
    (20*k+1)*2^b ≤ 2*c*D*cells n k H b D := by
  have y := mul_le_mul_of_nonneg_left (upper (H:=H) d B g a) (Nat.cast_nonneg (α:=ℝ) c)
  have z := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ (20*k+1)*2^b by positivity)
  have u : (20*(k:ℝ)+1)*2^b ≤ 2*c*D*(cells n k H b D:ℝ) := by
    push_cast at y
    linarith only [f,y,z]
  exact_mod_cast u

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L : ℕ, 0 < C ∧ ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      (20*k+1)*2^b ≤ C*cells n k H b D := by
  obtain ⟨c,L,p,f⟩ := FluxFloor.necessary bad
  obtain ⟨D,m,g,a,e⟩ := choose c p
  have dp := lt_of_lt_of_le (by positivity) a
  refine ⟨D,2*c*D,L,by positivity,?_⟩
  intro n k l w H b B
  exact extract (by omega) B g a e (f n k l w H b B)

def Bound := ∀ D C L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
  ∃ H ≥ 2, ∃ b ∈ cuts n k, C*cells n k H b D < (20*k+1)*2^b

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨D,C,L,_,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,k,l,d,H,_,b,B,z⟩ := p D C L
  exact z.not_ge (f n k l d H b B)

theorem old (p : SyracuseCriterion.Bound) : Bound := by
  intro D C L
  obtain ⟨n,k,l,d,H,u,b,B,w⟩ := p C L
  refine ⟨n,k,l,d,H,u,b,B,?_⟩
  have a : cells n k H b D ≤ (20*k+1)*(sites n H k b).card := by
    unfold cells
    apply (sum_le_sum fun _ _ => card_filter_le ..).trans
    rw [sum_const,card_range,smul_eq_mul]
  apply (Nat.mul_le_mul_left C a).trans_lt
  rw [mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left w (by omega)
#print axioms sufficient
end
end FluxCriterion
