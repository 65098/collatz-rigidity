import ResidueClip
namespace ResidueBand
open Finset Classical Clock24 CentralSupport StoppedVariance NearLanding
open ResidueLoad ResidueClip SyracuseSmooth
noncomputable section
variable {A : Family} {b n k M Q m : ℕ}

def band (n k M : ℕ) := Icc (50*n-(M+1)*k) (50*n+M*k)
def total (A : Family) (n k : ℕ) := ∑ b ∈ cuts n k, ((A b).card:ℝ)/2^b
def support (A : Family) (n k M Q m : ℕ) :=
  ∑ s ∈ band n k M, size A (cuts n k) Q m s

theorem width (n k M : ℕ) :
    (band n k M).card ≤ (2*M+2)*(k+1) := by
  unfold band
  rw [Nat.card_Icc]
  simp only [add_mul,mul_add,one_mul,mul_one,mul_assoc]
  omega

theorem inside (B : b ∈ cuts n k) {s : ℕ} (a : delta b s < M*k) :
    s ∈ band n k M := by
  obtain ⟨l,h⟩ := mem_Icc.mp B
  unfold delta at a
  apply mem_Icc.mpr
  rw [add_mul,one_mul]
  omega

theorem row (p : Bounded A) (B : b ∈ cuts n k) (d : n ≤ 2*(k*k))
    (v : 0 < k) (u : 0 < M) :
    ((A b).card:ℝ)/2^b ≤ 200/((M:ℝ)*M) +
      ∑ s ∈ band n k M, ∑ r, ((fiber A b s r).card:ℝ)/2^b := by
  let X := (Ico 1 (1+2^b)).filter fun x => breach (M*k) x b
  let Y := (A b).filter fun x => odds x b ∈ band n k M
  have sub : A b ⊆ X ∪ Y := by
    intro x h
    by_cases f : breach (M*k) x b
    · exact mem_union_left _ (mem_filter.mpr ⟨p b h,f⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,inside B (lt_of_not_ge fun e => f ⟨b,le_rfl,e⟩)⟩)
  have l : X.card*(M*M) ≤ 200*2^b := by
    have a : b ≤ 200*(k*k) := by have := (mem_Icc.mp B).2;omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*k by positivity)
    have c := (maximal (M*k) b b 1 le_rfl).trans (Nat.mul_le_mul_right (2^b) a)
    unfold X
    convert c using 1 <;> ring
  have h : (X.card:ℝ)/2^b ≤ 200/((M:ℝ)*M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast l
  have e : ∑ s ∈ band n k M, (((A b).filter fun z => odds z b = s).card:ℝ) =
      (Y.card:ℝ) := by
    have j := sum_fiberwise_of_maps_to (s:=Y) (g:=fun z => odds z b)
      (t:=band n k M) (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℝ))
    rw [sum_const,nsmul_eq_mul,mul_one] at j
    refine Eq.trans ?_ j
    apply sum_congr rfl
    intro s S
    have eq : Y.filter (fun z => odds z b = s) = (A b).filter fun z => odds z b = s := by
      ext z
      simp only [Y,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ S⟩,h.2⟩⟩
    simp [eq]
  simp_rw [ResidueLoad.line]
  rw [←sum_div,e]
  apply le_trans _ (add_le_add_left h _)
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card sub).trans (card_union_le X Y)

theorem estimate (p : Bounded A) (d : n ≤ 2*(k*k)) (v : 0 < k)
    (u : 0 < M) (q : 0 < Q) (g : 1 ≤ m) :
    total A n k ≤ ((cuts n k).card:ℝ)*(200/((M:ℝ)*M)) +
      (band n k M).card*(1/(Q:ℝ)+4*err m) + 2*3^m*support A n k M Q m := by
  apply (sum_le_sum fun _ h => row p h d v u).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_assoc,sum_comm]
  apply add_le_add le_rfl
  unfold support
  rw [mul_sum,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [sum_comm]
  exact ResidueClip.upper p g q _ _
#print axioms estimate
end
end ResidueBand
