import EventualMinimum

/-! The same majorant as for coalescence classes bounds the 19/20
moment of permanent minimum densities. -/
namespace EventualMinimum
open Finset Q3ShellCount ShellSharp PeriodPropagation ShellInput
open scoped Classical
open ShellClass (p base base_pos interp K major ratio paid major_nonneg)
variable {h : ℕ} {B : Finset ℕ}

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
  apply add_le_add _ ((size (d.trans s) (fun _ m => (mem_filter.mp m).2)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg rate_pos.le _)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ saved_pos,mul_comm]
  exact high l (fun _ m => (mem_Ico.mp (s (d m))).1)

theorem bound (l : 64≤h) (s : B ⊆ box h) :
    ∑ b ∈ B, (mass b)^p ≤ major h := by
  have r := rate_pos
  have d := ShellSum.nonneg
  have c := NearMix.base_pos.trans_le NearMix.le_C
  have q := saved_pos
  have v := base_pos
  have u : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
  apply le_of_mul_le_mul_left _ (pow_pos v h)
  apply (interpolate l s).trans
  unfold ShellInput.cost major ratio K
  apply le_trans (b:=(2:ℝ)^h*(15*(4*NearMix.C*(h:ℝ)^3 *
    (55*(2*(h:ℝ))^3*(rate/2)^h*ShellSum.D))/saved)+4*rate^h)
  · gcongr
    linarith
  rw [div_pow,div_pow]
  exact le_of_eq (by field_simp;ring)

theorem partialSum (a : ∀ b ∈ B, 2^64 ≤ b) :
    ∑ b ∈ B, (mass b)^p ≤ ∑' h, major h := by
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B.image Nat.log2)
    (fun _ m => mem_image_of_mem _ m)]
  apply le_trans _ (paid.sum_le_tsum (B.image Nat.log2) (fun h _ => major_nonneg h))
  apply sum_le_sum
  intro h t
  have q : 64≤h := by
    obtain ⟨b,m,rfl⟩ := mem_image.mp t
    exact (Nat.le_log2 (((Nat.two_pow_pos _).trans_le (a b m)).ne')).mpr (a b m)
  apply bound q
  intro b u
  obtain ⟨m,rfl⟩ := mem_filter.mp u
  have v := ((Nat.two_pow_pos _).trans_le (a b m)).ne'
  exact mem_Ico.mpr ⟨Nat.log2_self_le v,Nat.lt_log2_self⟩

theorem summable : Summable (fun b => (mass b)^((19:ℝ)/20)) := by
  apply (summable_nat_add_iff (2^64)).mp
  apply summable_of_sum_le (fun b => Real.rpow_nonneg (positive _) _) (c:=∑' h, major h)
  intro B
  let f (b : ℕ) := b + 2^64
  have g : Function.Injective f := fun _ _ e => Nat.add_right_cancel e
  have z := partialSum (B:=B.image f) (fun _ e => by
    obtain ⟨b,_,rfl⟩ := mem_image.mp e
    exact Nat.le_add_left ..)
  rwa [sum_image g.injOn] at z

#print axioms interpolate
#print axioms bound
#print axioms summable
end EventualMinimum
