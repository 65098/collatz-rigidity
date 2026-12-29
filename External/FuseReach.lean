import FuseDrift
namespace FuseReach
open FuseState
variable {P : State → Prop}

/-- If a predicate holds at the absorbing state and is inherited from
    either successor, it holds at every state. -/
theorem zero (start : P (0,0)) (step : ∀ w, P (lo w) ∨ P (hi w) → P w)
    (c : ℤ) : P (0,c) := by
  induction c using (measure (fun z : ℤ => z.natAbs)).wf.induction with
  | h c ih =>
    by_cases q : c=0
    · subst c;exact start
    by_cases u : c%2=0
    · apply step
      left
      simp only [lo,u,if_true]
      exact ih _ (show (c/2).natAbs < c.natAbs by omega)
    by_cases a : c=1
    · subst c
      exact step _ (.inl (step _ (.inl (step _ (.inr start)))))
    by_cases b : c= -1
    · subst c
      exact step _ (.inr (step _ (.inl (step _ (.inr start)))))
    apply step
    by_cases e : c%4=3
    · left
      simp only [lo,u,if_false]
      apply step
      right
      have v : ((3*c+1)/2)%2≠0 := by omega
      simp only [hi,v,if_false,Nat.sub_self,pow_zero]
      exact ih _ (show (((3*c+1)/2-1)/2).natAbs < c.natAbs by omega)
    right
    simp only [hi,u,if_false,if_true]
    apply step
    right
    have v : ((1-3*c)/2)%2≠0 := by omega
    simp only [hi,v,if_false,Nat.one_ne_zero,Nat.sub_self,pow_zero]
    exact ih _ (show (((1-3*c)/2-1)/2).natAbs < c.natAbs by omega)

theorem all (start : P (0,0)) (step : ∀ w, P (lo w) ∨ P (hi w) → P w)
    (w : State) : P w := by
  obtain ⟨h,c⟩ := w
  induction h generalizing c with
  | zero => exact zero start step _
  | succ h ih =>
    have f (z : ℤ) (a : z≠0) : P (h+1,z) := by
      induction z using (measure (fun z : ℤ => z.natAbs)).wf.induction with
      | h z recu =>
        apply step
        by_cases u : z%2=0
        · left
          simp only [lo,u,if_true]
          exact recu _ (show (z/2).natAbs < z.natAbs by omega) (by omega)
        right
        simp only [hi,u,if_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
        exact ih _
    by_cases u : c=0
    · subst c
      apply step
      right
      simp only [hi,Int.zero_emod,if_true]
      have a : (1:ℤ) < 3^(h+1) := one_lt_pow₀ (by norm_num) (by omega)
      exact f _ (by omega)
    exact f _ u
end FuseReach
