import ShellClassMass

/-! The 19/20 power sum of the densities of all true coalescence classes. -/
namespace ShellClass
open Finset Filter Topology FloorLaw Q3ShellCount ShellSharp
open PeriodPropagation ShellInput
noncomputable section
variable {h : ℕ} {B : Finset ℕ}

def K := 15*4*NearMix.C*55*8*ShellSum.D/saved
def major (h : ℕ) := (K*(h:ℝ)^6+4)*ratio^h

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

theorem paid : Summable major := by
  have q : ‖ratio‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos ratio_pos]; exact sharp
  have a := (summable_pow_mul_geometric_of_norm_lt_one 6 q).mul_left K
  have b := (summable_geometric_of_norm_lt_one q).mul_left 4
  unfold major
  simpa only [major,add_mul,mul_assoc] using a.add b

theorem major_nonneg (h : ℕ) : 0 ≤ major h := by
  have d := ShellSum.nonneg
  have c := NearMix.base_pos.trans_le NearMix.le_C
  have q := saved_pos
  have r := ratio_pos
  unfold major K
  positivity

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

#print axioms bound
#print axioms paid
#print axioms summable
end
end ShellClass
