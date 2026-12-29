import ShellClass
import ShellFloorDensity

/-! Finite class sums are the densities of invariant sets. The height
bound thus applies to all sufficiently large representatives together. -/
namespace ShellClass
open Finset Filter Topology FloorCanonical FloorLaw CrossScale Q3ShellCount ShellSharp
open PeriodPropagation ShellInput
open scoped Classical
noncomputable section
variable {h : ℕ} {B : Finset ℕ}

theorem high (l : 64≤h) (a : ∀ b ∈ B, 2^h ≤ b) :
    saved * (∑ b ∈ B, mass b) ≤ 15*cost h := by
  rw [finite]
  apply ShellFloorDensity.total (P:=fun x => least x ∈ B) l (by intro x; simp only [stable])
  intro x p t
  exact (a _ t).trans ((spec p).2.2 x p ⟨0,0,rfl⟩)

theorem tail (l : 64≤h) :
    saved * (∑' b : ℕ, mass (b + 2^h)) ≤ 15*cost h := by
  have s := ((summable_nat_add_iff (2^h)).mpr full.summable).hasSum
  apply le_of_tendsto (s.mul_left saved)
  filter_upwards with A
  let f (b : ℕ) := b + 2^h
  have g : Function.Injective f := fun _ _ e => Nat.add_right_cancel e
  have z := high (B:=A.image f) l (fun _ e => by
    obtain ⟨b,_,rfl⟩ := mem_image.mp e
    exact Nat.le_add_left ..)
  rw [←mul_sum]
  rwa [sum_image g.injOn] at z

def p : ℝ := 19/20
def base : ℝ := (2:ℝ)^p
def ratio : ℝ := rate/base

theorem base_pos : 0 < base := by unfold base; positivity

theorem ratio_pos : 0 < ratio := div_pos rate_pos base_pos

theorem sharp : ratio < 1 := by
  rw [ratio,div_lt_one base_pos]
  apply (pow_lt_pow_iff_left₀ rate_pos.le base_pos.le (by decide : 20≠0)).mp
  rw [base,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),p,
    show (19:ℝ)/20*(↑(20:ℕ)) = (19:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [rate]

theorem interp {x : ℝ} (a : 0≤x) (h : ℕ) : base^h*x^p ≤ (2:ℝ)^h*x + 1 := by
  have z : base^h=((2:ℝ)^h)^p := by
    rw [base,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm p]
  rw [z,←Real.mul_rpow (by positivity) a]
  rcases le_total ((2:ℝ)^h*x) 1 with e|e
  · exact (Real.rpow_le_one (by positivity) e (by norm_num [p])).trans
      (le_add_of_nonneg_left (by positivity))
  exact (Real.rpow_le_self_of_one_le e (by norm_num [p])).trans (by linarith)

theorem interpolate (l : 64≤h) (s : B ⊆ box h) :
    base^h * (∑ b ∈ B, (mass b)^p) ≤
      (2:ℝ)^h*(15*cost h/saved)+4*rate^h := by
  let A := B.filter (fun b => 0<mass b)
  have d : A ⊆ B := filter_subset ..
  have e : ∑ b ∈ B, (mass b)^p = ∑ b ∈ A, (mass b)^p := by
    symm
    apply sum_subset d
    intro b hb v
    have z : mass b = 0 := le_antisymm (le_of_not_gt fun u => v (mem_filter.mpr ⟨hb,u⟩)) (positive b)
    rw [z,Real.zero_rpow (by norm_num [p])]
  rw [e,mul_sum]
  apply (sum_le_sum (fun b _ => interp (positive b) h)).trans
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add _ (size (d.trans s) (fun _ m => (mem_filter.mp m).2))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ saved_pos,mul_comm]
  exact high l (fun _ m => (mem_Ico.mp (s (d m))).1)

#print axioms tail
#print axioms sharp
#print axioms interpolate
end
end ShellClass
