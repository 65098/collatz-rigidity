import StreamCost
import LoadFiber
import StripRoot
namespace RightStream
open Finset Classical StreamEdge StreamMix StreamCost SyracuseSmooth
noncomputable section
variable {x k : ℕ} {S : Finset ℕ}

theorem absolute (p : 0<x) (l : band x=k) :
    |delta x| ≤ (|rho (depth x) x - rho k x| + |rho (index x) x - rho k x| +
      3^(k+3)/2^(4*k)) / 2^(4*k) := by
  refine abs_le.mpr ⟨?_, charge p l⟩
  rw [neg_le]
  have a : (2:ℝ)^(4*k) ≤ x := by exact_mod_cast (bounds p l).1
  have t : (0:ℝ)<x := by positivity
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) a)
  have e : edge x ≤ rho (index x) x / x :=
    div_le_div_of_nonneg_left (pos ..) t (by linarith)
  rw [delta,neg_sub,mass]
  refine (sub_le_sub e le_rfl).trans ?_
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ t.le
  linarith only [le_abs_self (rho (index x) x - rho k x),
    neg_le_abs (rho (depth x) x - rho k x),
    show (0:ℝ) ≤ 3^(k+3)/2^(4*k) by positivity]
theorem rowAbs (p : 1 ≤ k) (g : ∀ x ∈ S, 0<x ∧ band x=k) :
    ∑ x ∈ S, |delta x| ≤ price k := by
  have q := variation p g depth (fun x m => mem_Icc.mpr (by rw [depth,(g x m).2];omega))
  have r := variation p g index (fun x m => address (g x m).1 (g x m).2)
  have v : (S.card:ℝ) ≤ (2:ℝ)^(4*k+4) := by
    have z : S ⊆ range (2^(4*k+4)) := fun x m => mem_range.mpr (bounds (g x m).1 (g x m).2).2
    exact_mod_cast (card_le_card z).trans (card_range _).le
  apply (sum_le_sum (fun x m => absolute (g x m).1 (g x m).2)).trans
  rw [←sum_div,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply (div_le_div_of_nonneg_right (add_le_add (add_le_add q r)
    (mul_le_mul_of_nonneg_right v (by positivity))) (by positivity)).trans
  unfold price
  rw [pow_add,pow_add (3:ℝ),pow_mul,div_pow]
  norm_num
  exact le_of_eq (by field_simp;ring)

theorem tailAbs (p : 1 ≤ k) (h : ∀ x ∈ S, 2^(4*k) ≤ x) : ∑ x ∈ S, |delta x| ≤ tail k := by
  let f := fun x => band x - k
  let B := S.image f
  have l (x) (a : x ∈ S) : 0<x ∧ k ≤ band x := by
    have y := (Nat.two_pow_pos _).trans_le (h x a)
    have := (Nat.le_log2 y.ne').mpr (h x a)
    exact ⟨y,by unfold band;omega⟩
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=B) (fun x a => mem_image_of_mem f a)]
  apply le_trans _ (((summable_nat_add_iff k).mpr paid).sum_le_tsum B
    (fun _ _ => by unfold price err C;positivity))
  apply sum_le_sum
  intro i _
  apply rowAbs (by omega)
  intro x a
  obtain ⟨m,g⟩ := mem_filter.mp a
  obtain ⟨v,u⟩ := l x m
  exact ⟨v,by unfold f at g;omega⟩

open LoadFiber CrossScale Clock24 RapidWeights in
theorem odds_eq {M H z y t : ℕ} (w : Window M H) (v : z ∈ targets H)
    (a : x ∈ LoadFiber.band M H z t) (g : y ∈ LoadFiber.band M H z t) :
    odds x t = odds y t :=
  le_antisymm (same w v a g) (same w v g a)

open StripRoot GuardArmStrip ExitRecord PrimitiveRoots OddCharge WordCover in
theorem unit (T L h : ℕ) : StripRoot.row T L h ≤ 1 := by
  have e : tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h)≤2^h := by
    apply FloorUnion.cover _ (fun j i => j+2^h=i)
    · exact fun i b a => ⟨i-2^h,by have := a.1;omega, Nat.sub_add_cancel a.1⟩
    · intro _ _ _ _ _ _ u v; omega
  unfold StripRoot.row
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast e

#print axioms tailAbs
#print axioms odds_eq
#print axioms unit
end
end RightStream
