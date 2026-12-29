import PlasmaCut

/-! Conditional transfer from a dyadic distinct-image bound to the
candidate count. The image bound is a hypothesis, not an axiom. -/
namespace PlasmaRank
open Finset Filter Topology CrossScale Q3ShellCount ShellSlope
noncomputable section
variable {k h : ℕ}

def B : ℝ := 1877/1000
def σ : ℝ := 751/400
def α : ℝ := 10001/10000

theorem one : 1 < σ := by norm_num [σ]
theorem sharp : σ^11 < 2^10 := by norm_num [σ]
theorem slack : 2^109 < B^120 := by norm_num [B]
theorem exponent : (9082961851/10000000000:ℝ) < 109/120 := by norm_num

theorem widthBound (p : 1 ≤ k) (h : ℕ) :
    (width (10000*k) (k*h):ℝ) ≤ 2*α^h := by
  have e : 2 ≤ α^10000 := by
    have w := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/10000 by norm_num) 10000
    rw [show α = 1 + 1/10000 by norm_num [α]]
    apply le_trans _ w
    norm_num
  have d : (k*h+10000*k-1)/(10000*k) ≤ h/10000 + 1 := by
    rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by positivity)]
    have a : h < (h/10000+1)*10000 := by omega
    have b := Nat.mul_lt_mul_of_pos_left a (by omega : 0 < k)
    apply lt_of_le_of_lt (Nat.sub_le _ _)
    rw [Nat.succ_mul]
    nlinarith only [b]
  unfold width
  push_cast
  apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d)
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pow_le_pow_left₀ (by norm_num) e (h/10000)).trans
  rw [←pow_mul]
  exact pow_le_pow_right₀ (by norm_num [α]) (Nat.mul_div_le h 10000)

theorem absorb (q : 1 ≤ k) :
    ∀ᶠ h : ℕ in atTop,
      2*((k:ℝ)*h+1)^2*((k:ℝ)*h*(width (10000*k) (k*h):ℝ)+1)*B^h ≤ σ^h := by
  have u := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num [α,B,σ] : 0 ≤ α*B/σ) (by norm_num [α,B,σ])).const_mul
      (4*((k:ℝ)+1)^3)
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 1] with h l p
  have z : 1 ≤ (h:ℝ) := by exact_mod_cast p
  have m : 1 ≤ α^h := one_le_pow₀ (by norm_num [α])
  have a : (k:ℝ)*h+1 ≤ (k+1:ℝ)*h := by linarith
  have b : (k:ℝ)*h*(width (10000*k) (k*h):ℝ)+1 ≤ ((k+1:ℝ)*h)*(2*α^h) := by
    have w := mul_le_mul_of_nonneg_left (widthBound q h)
      (by positivity : 0 ≤ (k:ℝ)*h)
    nlinarith only [w,m,z,mul_le_mul_of_nonneg_right z (by linarith : 0 ≤ α^h)]
  have r : 4*((k:ℝ)+1)^3*((h:ℝ)^3*(α*B/σ)^h) ≤ 1 := le_of_lt l
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_one (by norm_num [σ])] at r
  apply le_trans _ r
  apply le_trans (b:=2*(((k:ℝ)+1)*h)^2*(((k+1:ℝ)*h)*(2*α^h))*B^h)
  · have : 0 < B := by norm_num [B]
    gcongr
  rw [mul_pow α]
  exact le_of_eq (by ring)

def Distinct : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ h : ℕ in atTop, (((box h).image (PlasmaCut.Z (k*h))).card:ℝ) ≤ B^h

theorem bound (a : Distinct) :
    ∃ L : ℕ, 64≤L ∧ ∃ D : ℝ, 0<D ∧ ∀ {x h : ℕ} {U : Finset ℕ},
      0<x → Function.Injective (run x) → U ⊆ box h →
      (∀ z ∈ U, candidate L x z) → (U.card:ℝ) ≤ D*σ^h := by
  obtain ⟨k,p,w⟩ := a
  obtain ⟨N,u⟩ := eventually_atTop.mp (w.and (absorb p))
  refine ⟨10000*k,by omega,2^N,by positivity,?_⟩
  intro x h U o g q t
  have s := one_le_pow₀ one.le (n:=h)
  by_cases r : h<N
  · have e : U.card ≤ 2^h := (card_le_card q).trans (by
      rw [box,Nat.card_Ico,pow_succ]
      omega)
    apply le_trans _ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^N) s)
    exact_mod_cast e.trans (Nat.pow_le_pow_right (by decide) r.le)
  obtain ⟨e,b⟩ := u h (le_of_not_gt r)
  have d := Nat.cast_le (α:=ℝ) |>.mpr (PlasmaCut.count (by omega) o g t (k*h))
  push_cast at d
  have m := (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (image_mono (f:=PlasmaCut.Z (k*h)) q))).trans e
  apply le_trans _ (le_mul_of_one_le_left (by linarith : 0 ≤ σ^h)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=N)))
  exact d.trans ((mul_le_mul_of_nonneg_left m (by positivity)).trans b)

#print axioms sharp
#print axioms slack
#print axioms bound
end
end PlasmaRank
