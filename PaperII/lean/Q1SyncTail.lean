import Q1SyncIdentity

/-! Unconditional estimates for all clock deadlines and all powers of three. -/
noncomputable section
open Filter Topology ActiveWalk
open RankAudit.Clock (badAdd badDiv)
namespace Q1Sync

theorem affine_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ t h c : ℕ,
      proportion t (bad t h c) ≤ C * (1+(h:ℝ)+Real.sqrt c) / Real.sqrt ((t:ℝ)+1) := by
  obtain ⟨D⟩ := existsBudget
  refine ⟨58*D.B,by linarith [D.pos],?_⟩
  intro t h c
  rw [exact_bad,le_div_iff₀ (by positivity : 0 < Real.sqrt ((t:ℝ)+1)),mul_comm]
  have b0 := D.pos
  have p : 0 ≤ (h:ℝ) + Real.sqrt c := by positivity
  by_cases z : t = 0
  · subst t
    rw [tree,Nat.cast_zero,zero_add,Real.sqrt_one,one_mul]
    have e : live (h,(c:ℤ)) ≤ 1 := by unfold live; split <;> norm_num
    nlinarith only [e,b0,p,mul_nonneg (show (0:ℝ) ≤ D.B by linarith) p]
  have q := survive_sqrt D (h,(c:ℤ)) t (by omega)
  have a := cap_state D h (c:ℤ)
  change height D (h,(c:ℤ)) ≤ (h:ℝ) + Real.sqrt (c:ℝ) + D.B at a
  linarith only [q,a,mul_le_mul_of_nonneg_right b0 p]

def badPow (t h : ℕ) := bad t h 0

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      proportion t (badAdd t) ≤ C / Real.sqrt ((t:ℝ)+1) ∧
      proportion t (badDiv t) ≤ C / Real.sqrt ((t:ℝ)+1) ∧
      ∀ h : ℕ, proportion t (badPow t h) ≤ C * (1+(h:ℝ)) / Real.sqrt ((t:ℝ)+1) := by
  obtain ⟨C,hC,upper⟩ := affine_tail
  refine ⟨3*C,by positivity,?_⟩
  intro t
  have k : 0 ≤ Real.sqrt ((t:ℝ)+1) := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [add_eq]
    apply (upper t 0 2).trans
    apply div_le_div_of_nonneg_right _ k
    have u : Real.sqrt (2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    push_cast
    nlinarith
  · rw [div_eq]
    apply (upper t 1 0).trans
    apply div_le_div_of_nonneg_right _ k
    simp only [Nat.cast_zero,Nat.cast_one,Real.sqrt_zero,add_zero]
    linarith
  · intro h
    apply (upper t h 0).trans
    apply div_le_div_of_nonneg_right _ k
    rw [Nat.cast_zero,Real.sqrt_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem vanish {E : ℕ → Finset ℕ} {C : ℝ}
    (a : ∀ t, proportion t (E t) ≤ C / Real.sqrt ((t:ℝ)+1)) :
    Tendsto (fun t => proportion t (E t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (t:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  exact squeeze_zero (fun t => by unfold proportion; positivity) a
    ((Real.tendsto_sqrt_atTop.comp h).const_div_atTop C)

theorem badAdd_limit :
    Tendsto (fun t : ℕ => ((badAdd t).card : ℝ) / 2^t) atTop (𝓝 0) := by
  obtain ⟨_,_,f⟩ := uniform
  exact vanish (E:=badAdd) (fun t => (f t).1)

theorem badDiv_limit :
    Tendsto (fun t : ℕ => ((badDiv t).card : ℝ) / 2^t) atTop (𝓝 0) := by
  obtain ⟨_,_,f⟩ := uniform
  exact vanish (E:=badDiv) (fun t => (f t).2.1)

theorem badPow_limit (h : ℕ) :
    Tendsto (fun t : ℕ => ((badPow t h).card : ℝ) / 2^t) atTop (𝓝 0) := by
  obtain ⟨_,_,f⟩ := uniform
  exact vanish (E:=fun t => badPow t h) (fun t => (f t).2.2 h)

theorem affine_limit (h c : ℕ) :
    Tendsto (fun t : ℕ => ((bad t h c).card : ℝ) / 2^t) atTop (𝓝 0) := by
  obtain ⟨_,_,f⟩ := affine_tail
  exact vanish (E:=fun t => bad t h c) (fun t => f t h c)

#print axioms affine_tail
#print axioms uniform
#print axioms badAdd_limit
#print axioms badDiv_limit
#print axioms badPow_limit
#print axioms affine_limit
end Q1Sync
