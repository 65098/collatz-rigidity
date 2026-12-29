import UnitWordPrice
import UnitBudgetWords

/-! The endpoint estimate remains summable for a much wider terminal
exponent interval, without changing the lower prefix constraint. -/
namespace RecordMix
open Finset UnitWord UnitBudget UnitBudgetPrice UnitBudgetWords StreamEdge
open SyracuseBalance Classical
noncomputable section

theorem estimate {A : Finset (List ℕ)} {i q : ℕ}
    (a : ∀ w ∈ A, w.length = i ∧ slow 0 w ∧ w.sum ≤ 10*i)
    (r : 8*q ≤ i) {f : ℕ → ℝ} (g : Function.Periodic f (3^q))
    (p : ∀ z, 0 ≤ f z) (y : ℕ) :
    op A f y ≤ 4 * fee 0 i * mean q f := by
  let E := A.filter (legal y)
  have l : ∀ w ∈ E, legal y w ∧ w.length=i ∧ slow 0 w ∧ w.sum ≤ 10*i :=
    fun w u => ⟨(mem_filter.mp u).2,a w (mem_filter.mp u).1⟩
  have m : ∀ w ∈ E, w.sum ∈ range (10*i+1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (l w hw).2.2.2)
  unfold op kernel
  rw [←sum_filter,←sum_fiberwise_of_maps_to (g:=List.sum) m]
  apply le_trans (b := ∑ _s ∈ range (10*i+1), 5 * (2:ℝ)^0 * mean q f)
  · apply sum_le_sum
    intro s _
    have h : ∀ w ∈ E.filter (fun w => w.sum=s),
        legal y w ∧ w.length=i ∧ w.sum=s ∧ slow 0 w := by
      intro w hw
      obtain ⟨u,e⟩ := mem_filter.mp hw
      exact ⟨(l w u).1,(l w u).2.1,e,(l w u).2.2.1⟩
    have t := UnitWord.fixed h r (fun z : Z q => f z.val) (fun z => p z.val)
    simp only [ZMod.val_natCast,g.map_mod_nat,sum_zmod] at t
    apply le_trans _ t
    apply le_of_eq
    apply sum_congr rfl
    intro w hw
    rw [(h w hw).2.1,(h w hw).2.2.1]
  rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc]
  have u : 0 ≤ mean q f := div_nonneg (sum_nonneg (fun z _ => p z)) (by positivity)
  apply mul_le_mul_of_nonneg_right _ u
  unfold fee
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem mix {A : Finset (List ℕ)} {i m q : ℕ}
    (a : ∀ w ∈ A, w.length = i ∧ slow 0 w ∧ w.sum ≤ 10*i)
    (r : 8*q ≤ i) (p : 1 ≤ m) (b : m ≤ q) (y : ℕ) :
    |op A (rho q) y - op A (rho m) y| ≤ 4 * fee 0 i * SyracuseSmooth.err m := by
  have g : Function.Periodic (fun x => |rho q x - rho m x|) (3^q) := by
    intro x
    dsimp only
    rw [rho_period q x,rho_period_of_le b x]
  have v := estimate a r g (fun _ => abs_nonneg _) y
  apply le_trans _ (v.trans (mul_le_mul_of_nonneg_left (mean_diff p b)
    (mul_nonneg (by norm_num) (fee_pos 0 i).le)))
  unfold op
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  unfold kernel
  split
  · rw [←mul_sub,abs_mul,abs_of_pos (factor_pos _ _)]
  simp

theorem bound {A : Finset (List ℕ)} {i : ℕ} (l : 32 ≤ i)
    (a : ∀ w ∈ A, w.length = i ∧ slow 0 w ∧ w.sum ≤ 10*i) (y : ℕ) :
    op A (rho (1+k (i+1))) y ≤ op A (rho (k i)) y + 4*price (charge 0) i := by
  have t : 8*(1+k (i+1)) ≤ i ∧ 1 ≤ k i ∧ k i ≤ 1+k (i+1) := by unfold k; omega
  have e := (abs_le.mp (mix a t.1 t.2.1 t.2.2 y)).2
  linarith only [e, mix_le 0 i]

#print axioms estimate
#print axioms mix
#print axioms bound
end
end RecordMix
