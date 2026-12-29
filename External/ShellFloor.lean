import ShellTarget

/-! Count near-critical cuts ending at any forward minimum, without
charging separately for different destinations. -/
namespace ShellFloor
open Finset CrossScale Clock24
open ShellSharp (rate rate_pos)
open ShellSlope (width)
open ShellTarget (candidate)
open Q3ShellCount (box)
variable {y z L h : ℕ} {U : Finset ℕ}

theorem heavy (l : 0<L) (b : z ∈ box h) (p : ∀ i, y ≤ run y i)
    (a : candidate L y z) : 2^h ≤ 2*width L h*3^odds z h := by
  by_cases k : 2^h ≤ width L h*3^odds z h
  · rw [mul_assoc]
    omega
  obtain ⟨t,d,u,e⟩ := ShellTarget.short l a (lt_of_not_ge k)
  have m : y ≤ run z h := by
    have r := p (h-t)
    rwa [←e,←shifted,Nat.add_sub_of_le d,e] at r
  have w : z ≤ width L h*y := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<3^odds z t)
    apply (RecordShort.tight u).1.trans
    rw [e,mul_right_comm (width L h)]
    exact Nat.mul_le_mul_right y (u t le_rfl)
  apply (mem_Ico.mp b).1.trans (w.trans _)
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (m.trans (Q3ShellCount.top b).le)

theorem shell (l : 0<L) (b : U ⊆ box h)
    (a : ∀ z ∈ U, ∃ y, (∀ i, y ≤ run y i) ∧ candidate L y z) :
    (U.card:ℝ) ≤ 2*(width L h:ℝ)*rate^h := by
  have t := ShellSharp.segment (h:=h) (A:=2*width L h) (E:=U)
    (fun z hz => by
      obtain ⟨y,p,u⟩ := a z hz
      exact heavy l (b hz) p u) (2^h) (by rw [←mul_two,←pow_succ]; exact b)
  push_cast at t
  exact t

theorem shell_poly (l : 0<L) (b : U ⊆ box h)
    (a : ∀ z ∈ U, ∃ y, (∀ i, y ≤ run y i) ∧ candidate L y z) :
    (U.card:ℝ) ≤ 2*((h:ℝ)+1)^3*(width L h:ℝ)*rate^h := by
  have p := rate_pos
  apply (shell l b a).trans
  gcongr
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by simp))

theorem fiber {h : ℕ} (a : ∀ z ∈ U, ∃ y, (∀ i, y ≤ run y i) ∧ candidate L y z) :
    U.filter (fun z => Nat.log2 z = h) ⊆ Q3ShellCount.box h := by
  intro z hz
  obtain ⟨m,rfl⟩ := mem_filter.mp hz
  obtain ⟨_,_,w,_⟩ := a z m
  have n : z ≠ 0 := by omega
  exact mem_Ico.mpr ⟨Nat.log2_self_le n,lt_of_not_ge (fun t =>
    ((Nat.le_log2 n).mpr t).not_gt (Nat.lt_succ_self _))⟩

theorem large_sharp (l : 64 ≤ L)
    (a : ∀ z ∈ U, ∃ y, (∀ i, y ≤ run y i) ∧ candidate L y z) (b : ∀ z ∈ U, 2^L ≤ z) :
    (∑ z ∈ U, 1/(z:ℝ)) ≤ 10*((L:ℝ)+1)^3*(rate/2)^L*ShellSum.D := by
  have u : ∀ h ∈ U.image Nat.log2, L ≤ h := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    obtain ⟨_,_,w,_⟩ := a z hz
    exact (Nat.le_log2 (by omega : z ≠ 0)).mpr (b z hz)
  have q := ShellSum.tail l (by norm_num [rate] : 0 ≤ rate/2) (by norm_num [rate]) u
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2))
    (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  have d := fiber (h:=h) a
  apply le_trans (b:=∑ _z ∈ U.filter (fun z => Nat.log2 z = h), 1/(2:ℝ)^h)
  · refine sum_le_sum (fun z hz => one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (mem_Ico.mp (d hz)).1
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (shell_poly (by omega : 0<L) d
    (fun z hz => a z (mem_filter.mp hz).1)) (by positivity : (0:ℝ) ≤ 1/2^h))
  rw [div_pow]
  exact le_of_eq (by ring)

theorem large (l : 64 ≤ L)
    (a : ∀ z ∈ U, ∃ y, (∀ i, y ≤ run y i) ∧ candidate L y z) (b : ∀ z ∈ U, 2^L ≤ z) :
    (∑ z ∈ U, 1/(z:ℝ)) ≤ 55*((L:ℝ)+1)^3*(rate/2)^L*ShellSum.D := by
  have g : 0 ≤ ∑ z ∈ U, 1/(z:ℝ) := sum_nonneg (fun _ _ => by positivity)
  linarith only [large_sharp l a b,g]

#print axioms heavy
#print axioms shell
#print axioms large_sharp
#print axioms large
end ShellFloor
