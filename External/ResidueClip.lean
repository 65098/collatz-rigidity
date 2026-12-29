import ResidueLoad
namespace ResidueClip
open Finset Classical SyracuseBalance SyracuseSmooth ResidueLoad Erdos1135.Tao Erdos1135.ND.PositiveDensity
noncomputable section
variable {A : Family} {B : Finset ℕ} {s m Q : ℕ}

def kept (A : Family) (B : Finset ℕ) (Q m s : ℕ) :=
  univ.filter fun r : Z s =>
    1 ≤ (Q:ℝ)*3^s*load A B s r ∧ (3:ℝ)^s*load A B s r ≤ 4*3^m

def size (A : Family) (B : Finset ℕ) (Q m s : ℕ) :=
  ((kept A B Q m s).card:ℝ)/3^s

theorem excess (p : Bounded A) (g : 1 ≤ m) (B : Finset ℕ) (s : ℕ) :
    ∃ f : Z s → ℝ, (∀ r, 0 ≤ f r) ∧ (∑ r, f r) ≤ err m ∧
      ∀ r, load A B s r ≤ 2*3^m/3^s + 2*f r := by
  by_cases a : m ≤ s
  · let U := taoZModPowUniformLift a (syracPMFMassVector m)
    let f := fun z : Z s => |P s z - U z|
    have e : ∑ z : Z s, f z ≤ err m := by
      have y := explicitSyracuseMixing_six s m g a
      rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift a] at y
      exact y
    refine ⟨f,fun _ => abs_nonneg _,e,fun r => (price p B s r).trans ?_⟩
    have d : U r ≤ (3:ℝ)^m/3^s := by
      unfold U taoZModPowUniformLift zmodPowFiberAverageScale
      push_cast
      exact (mul_le_mul_of_nonneg_left (one m _) (by positivity)).trans (mul_one _).le
    have w : P s r - U r ≤ f r := le_abs_self _
    rw [mul_div_assoc]
    linarith only [d,w]
  refine ⟨fun _ => 0,fun _ => le_rfl,by simp;unfold err C;positivity,fun r => ?_⟩
  have e : (1:ℝ) ≤ 3^m/3^s := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_div_assoc]
  linarith only [e,price p B s r,one s r]

theorem upper (p : Bounded A) (g : 1 ≤ m) (q : 0 < Q) (B : Finset ℕ) (s : ℕ) :
    ∑ r, load A B s r ≤ 1/(Q:ℝ) + 4*err m + 2*3^m*size A B Q m s := by
  obtain ⟨f,h,w,e⟩ := excess p g B s
  let U := kept A B Q m s
  have t (r : Z s) : load A B s r ≤ 1/((Q:ℝ)*3^s) + 4*f r +
      (if r ∈ U then 2*(3:ℝ)^m/3^s else 0) := by
    split
    · linarith only [e r,h r,show 0 ≤ 1/((Q:ℝ)*3^s) by positivity]
    rename_i a
    by_cases l : 1 ≤ (Q:ℝ)*3^s*load A B s r
    · have hi : 4*(3:ℝ)^m < 3^s*load A B s r :=
        lt_of_not_ge fun v => a (mem_filter.mpr ⟨mem_univ _,l,v⟩)
      have y : 4*(3:ℝ)^m/3^s < load A B s r := by
        rwa [div_lt_iff₀ (by positivity),mul_comm (load A B s r)]
      have d := e r; rw [mul_div_assoc] at y d
      linarith only [d,y,show 0 ≤ 1/((Q:ℝ)*3^s) by positivity]
    have v : load A B s r ≤ 1/((Q:ℝ)*3^s) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (lt_of_not_ge l).le
    linarith only [v,h r]
  have a := sum_le_sum (s:=univ) (fun r _ => t r)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,sum_const,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul] at a
  push_cast at a
  rw [show (3:ℝ)^s*(1/(Q*3^s:ℝ))=1/Q by field_simp] at a
  unfold size
  unfold U at a
  rw [show ((kept A B Q m s).card:ℝ)*(2*3^m/3^s) =
      2*3^m*((kept A B Q m s).card/3^s:ℝ) by ring] at a
  linarith only [a,w]
#print axioms upper
end
end ResidueClip
