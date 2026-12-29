import PlasmaMerge
import PlasmaOuter
import PeriodSources
import UnitBudgetLayer
import PeriodPath

/-! Harmonic row bound for distant odd Syracuse targets. -/
namespace PlasmaLarge
open Finset PlasmaMerge Q1Retention CrossScale
noncomputable section

theorem digit {x : ℕ} (o : x%2=1) : ∃ e : ℕ, 0<e ∧ 2^e*S x=3*x+1 := by
  obtain ⟨d,a⟩ := PeriodSources.power (T x)
  refine ⟨d+1, by omega, ?_⟩
  rw [pow_succ',mul_assoc,S,←a]
  unfold T
  split <;> omega

theorem back {x y : ℕ} (o : x%2=1) (s : S x=y) : 2*y ≤ 3*x+1 := by
  obtain ⟨e,p,t⟩ := digit o
  rw [s] at t
  rw [←t]
  exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0<2) p)

theorem layer {A : Finset ℕ} {y : ℕ} (p : 5 ≤ y)
    (h : ∀ x ∈ A, x%2=1 ∧ S x=y) :
    (∑ x ∈ A, 1/(x:ℝ)) ≤ (5/2:ℝ)/y := by
  have u : ∀ x ∈ A, ∃ e : ℕ, 0<e ∧ 2^e*y=3*x+1 := by
    intro x hx
    rw [←(h x hx).2]
    exact digit (h x hx).1
  choose! d hd eq using u
  have inj : Set.InjOn d (A : Set ℕ) := by
    intro x hx z hz t
    have a := eq x hx
    rw [t,eq z hz] at a
    omega
  have v := UnitBudgetLayer.bound 0 y (A.image d) (by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hd x hx)
  rw [filter_eq_self.mpr (by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [eq x hx]
    omega),sum_image inj] at v
  simp only [PeriodPath.init,mul_one] at v
  have b := v.trans (PeriodAtom.bound 1 y)
  rw [pow_one] at b
  have yp : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have r := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 5/(4*(y:ℝ)))
  rw [sum_mul] at r
  refine le_trans ?_ (r.trans (le_of_eq (by ring)))
  apply sum_le_sum
  intro x hx
  have l := back (h x hx).1 (h x hx).2
  have m : (3:ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
  have xp : (0:ℝ) < x := by linarith
  have e : (2:ℝ)^d x * y = 3*x+1 := by exact_mod_cast eq x hx
  field_simp
  nlinarith only [e,m]

theorem orbit_odd {x : ℕ} (o : x%2=1) (j : ℕ) : S^[j] x % 2 = 1 := by
  cases j with
  | zero => exact o
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact (description _ (tpos _ (orbitPos x (by omega) j))).2.1

theorem far {U : Finset ℕ} (h : ∀ x ∈ U, x%2=1) {j y : ℕ}
    (a : 6 * (3/2:ℝ)^j ≤ y+1) (m : ∀ x ∈ U, S^[j] x = y) :
    (∑ x ∈ U, 1/(x:ℝ)) ≤ (5/2:ℝ)^j/y := by
  induction j generalizing U y with
  | zero =>
    rw [pow_zero]
    have s : U ⊆ {y} := fun x hx => mem_singleton.mpr (m x hx)
    simpa using sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => 1/(x:ℝ)) s
      (fun _ _ _ => by positivity)
  | succ j ih =>
    let A := U.image (S^[j])
    have p : 5 ≤ y := by
      have q : (5:ℝ) ≤ y := by
        linarith [one_le_pow₀ (show (1:ℝ) ≤ 3/2 by norm_num) (n:=j+1)]
      exact_mod_cast q
    have w (x) (hx : x ∈ A) : x%2=1 ∧ S x=y := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact ⟨orbit_odd (h z hz) j, by simpa only [Function.iterate_succ_apply'] using m z hz⟩
    rw [← sum_fiberwise_of_maps_to (g:=S^[j]) (t:=A) (fun x hx => mem_image_of_mem _ hx)]
    have l := mul_le_mul_of_nonneg_left (layer p w) (by positivity : 0 ≤ (5/2:ℝ)^j)
    rw [mul_sum] at l
    refine le_trans ?_ (l.trans (le_of_eq (by rw [pow_succ]; ring)))
    apply sum_le_sum
    intro x hx
    rw [←mul_div_assoc,mul_one]
    apply ih (fun z hz => h z (mem_filter.mp hz).1) _ (fun z hz => (mem_filter.mp hz).2)
    have b : 2*(y:ℝ) ≤ 3*x+1 := by exact_mod_cast back (w x hx).1 (w x hx).2
    rw [pow_succ] at a
    linarith only [a,b]

theorem large {U : Finset ℕ} (h : ∀ x ∈ U, x%2=1) {n j y : ℕ}
    (a : 5 ≤ n) (b : j ≤ n+1) (c : 3^n < y) :
    row U (fun x => 1/x) (S^[j]) y ≤ (5/2:ℝ)^j / y := by
  apply far (fun x hx => h x (mem_filter.mp hx).1) _ (fun x hx => (mem_filter.mp hx).2)
  have q : (3:ℝ)^n < y := by exact_mod_cast c
  have t : 9 ≤ (2:ℝ)^n := by
    exact le_trans (by norm_num : (9:ℝ) ≤ 2^5) (pow_le_pow_right₀ (by norm_num) a)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) b) (by norm_num : (0:ℝ) ≤ 6))
  apply le_trans _ (show (3:ℝ)^n ≤ y+1 by linarith)
  rw [pow_succ,div_pow]
  field_simp
  nlinarith only [t,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (3:ℝ)^n)]

theorem outside {U : Finset ℕ} (h : ∀ x ∈ U, x%2=1) {n j y : ℕ}
    (a : 5 ≤ n) (b : j ≤ n+1) (c : 3^n < y) :
    row U (fun x => 1/x) (S^[j]) y ≤ (5/2:ℝ)*(5/6:ℝ)^n := by
  apply le_trans (large h a b c)
  have q : (3:ℝ)^n < y := by exact_mod_cast c
  apply le_trans (div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/2) b)
    (by positivity) q.le)
  rw [pow_succ',mul_div_assoc,←div_pow]
  norm_num

open PlasmaOuter in
theorem error {U : Finset ℕ} (h : ∀ x ∈ U, x%2=1) {n : ℕ} (a : 5 ≤ n) :
    |(harmonic U (n+1) - harmonic U n) -
      (window U (fun x => 1/x) (S^[n+1]) (3^n) - window U (fun x => 1/x) (S^[n]) (3^n))| ≤
      (5/2:ℝ)*(5/6:ℝ)^n * ∑ x ∈ U, 1/(x:ℝ) :=
  PlasmaOuter.error (fun x _ => by positivity) (by positivity)
    (fun _ _ => outside h a (Nat.le_succ _))
    (fun _ _ => outside h a le_rfl)

#print axioms large
#print axioms error
end
end PlasmaLarge
