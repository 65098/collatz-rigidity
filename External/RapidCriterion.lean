import RapidEstimate
namespace RapidCriterion
open Finset Classical GateTest TimedClock RapidEstimate RapidSites GridVisit
noncomputable section
variable {M n : ℕ}

theorem contains (M J : ℕ) :
    PrimitiveRoots.tally (fun i => ¬Converges (M+i)) M ≤ (late M J).card := by
  rw [←FuseLocal.tally]
  unfold FuseLocal.rootSet
  apply card_le_card_of_injOn (fun i => M+i)
  · intro i u
    obtain ⟨w,g⟩ := mem_filter.mp u
    have := mem_range.mp w
    dsimp only
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun f => g (sound safe f)⟩
  exact fun _ _ _ _ h => Nat.add_left_cancel h

theorem small {c : ℕ} (q : 8*c ≤ n) : (c:ℝ)*(4/(n+1:ℝ)^4) ≤ 1/2 := by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have f : 8*(c:ℝ) ≤ (n+1:ℝ)^4 := by
    have u : 8*c ≤ (n+1)^4 := (q.trans (Nat.le_succ _)).trans
      (Nat.le_self_pow (by decide) (n+1))
    exact_mod_cast u
  linarith

theorem necessary (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, ∀ J, 1 ≤ (D:ℝ)*residual M J := by
  obtain ⟨c,K,g⟩ := BoundaryDensity.both h
  have p : 0<c := by
    have f := (g (K+1) (by omega)).2
    by_contra! l
    rw [show c=0 by omega,zero_mul] at f
    omega
  refine ⟨192980*c,K+2^(2^60+8*c),by omega,?_⟩
  intro M l J
  have v : 2^(2^60+8*c) ≤ M := by omega
  have z := (Nat.two_pow_pos _).trans_le v
  have u : 2^60+8*c ≤ bits M := by
    have := (Nat.le_log2 z.ne').mpr v
    unfold bits;omega
  have r := (g M ((Nat.le_add_right _ _).trans l)).2.trans (Nat.mul_le_mul_left c (contains M J))
  have j : (1:ℝ) ≤ (c:ℝ)*((late M J).card/M) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast r
  have t := j.trans (mul_le_mul_of_nonneg_left (bound z (by omega) J) (Nat.cast_nonneg c))
  push_cast
  linarith only [t,small (show 8*c ≤ bits M by omega)]

def sparse := ∀ D L : ℕ, 0<D → ∃ M ≥ L, ∃ J, (D:ℝ)*residual M J < 1

theorem sufficient (h : sparse) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨D,L,q,t⟩ := necessary ⟨x,p,e⟩
  obtain ⟨M,l,J,w⟩ := h D L q
  exact w.not_ge (t M l J)
#print axioms sufficient
end
end RapidCriterion
