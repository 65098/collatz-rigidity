import UnitWordKernel

/-! Periodic smoothing and finite mean identities for word collections. -/
namespace UnitWord
open Finset SyracuseBalance Classical
noncomputable section

theorem sum_zmod (q : ℕ) (f : ℕ → ℝ) :
    (∑ z : Z q, f z.val) = ∑ y ∈ range (3^q), f y := by
  apply sum_nbij ZMod.val
  · intro z _
    exact mem_range.mpr (ZMod.val_lt z)
  · exact (ZMod.val_injective _).injOn
  · intro y hy
    exact ⟨(y : Z q), mem_univ _, by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hy)]⟩
  · intros; rfl

def fee (B i : ℕ) : ℝ := (3*(i:ℝ)+B+1) * (5 * (2:ℝ)^B)

theorem fee_pos (B i : ℕ) : 0 < fee B i := by unfold fee; positivity

theorem estimate {B i q : ℕ} {A : Finset (List ℕ)} {f : ℕ → ℝ}
    (h : ∀ w ∈ A, w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w)
    (r : 8*q ≤ i) (g : Function.Periodic f (3^q)) (p : ∀ z, 0 ≤ f z) (y : ℕ) :
    (∑ w ∈ A, kernel w f y) ≤ fee B i * mean q f := by
  let E := A.filter (legal y)
  have l : ∀ w ∈ E, legal y w ∧ w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w :=
    fun w a => ⟨(mem_filter.mp a).2,h w (mem_filter.mp a).1⟩
  have a := smooth l r (fun z : Z q => f z.val) (fun z => p z.val)
  simp only [ZMod.val_natCast,g.map_mod_nat,sum_zmod] at a
  unfold kernel
  rw [←sum_filter]
  apply le_trans _ a
  apply le_of_eq
  apply sum_congr rfl
  intro w u
  rw [(l w u).2.1]

theorem sum_period {i q : ℕ} {A : Finset (List ℕ)} {f : ℕ → ℝ}
    (h : ∀ w ∈ A, w.length=i ∧ ∀ a ∈ w, 0<a)
    (p : Function.Periodic f (3^q)) :
    Function.Periodic (fun y => ∑ w ∈ A, kernel w f y) (3^(q+i)) := by
  intro y
  apply sum_congr rfl
  intro w u
  rw [←(h w u).1]
  exact kernel_period (h w u).2 p y

theorem sum_mean {i q : ℕ} {A : Finset (List ℕ)} {f : ℕ → ℝ}
    (h : ∀ w ∈ A, w.length=i ∧ ∀ a ∈ w, 0<a)
    (p : Function.Periodic f (3^q)) :
    mean (q+i) (fun y => ∑ w ∈ A, kernel w f y) =
      mean q f * ∑ w ∈ A, (1/2:ℝ)^w.sum := by
  rw [mean,sum_comm,sum_div,mul_sum]
  apply sum_congr rfl
  intro w u
  rw [←(h w u).1]
  change mean (q+w.length) (kernel w f) = _
  rw [kernel_mean (h w u).2 p,div_pow,one_pow,mul_one_div]

#print axioms estimate
#print axioms sum_period
#print axioms sum_mean
end
end UnitWord
