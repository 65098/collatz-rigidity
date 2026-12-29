import TimedPush
namespace TimedStock
open Finset Classical StreamClock TimedPush StreamPush SyracuseSmooth
noncomputable section
variable {d m B R : ℕ}

def C : ℝ := 3+4*err 1
def budget (d m R : ℕ) := (R*d)*(2000*m)

theorem shellCap {b : ℕ} (v : 8 ≤ b) {S : Finset ℕ} (h : S ⊆ shell b) : amount S ≤ C := by
  have u := card_le_card h
  rw [shell,Nat.card_Ico,pow_succ] at u
  have f : (S.card:ℝ)/2^b ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show S.card ≤ 2^b by omega)
  apply (StreamFlow.ends v h (by decide : 1≤1)).trans
  unfold C
  rw [pow_one]
  linarith only [f]

theorem upper (q : 2 ≤ m) (p : 2^(4*m) ≤ B) (d : ℕ) :
    stock B 0 (low d m) ≤ d*C := by
  let S := box (avoids B 0) 0 (low d m)
  have g (x) (a : x ∈ S) : 0<x ∧ 8 ≤ x.log2 ∧ x.log2 < d := by
    obtain ⟨v,h⟩ := mem_filter.mp a
    have y := p.trans_lt (start h)
    have r := (Nat.two_pow_pos _).trans y
    have l := (Nat.le_log2 r.ne').mpr y.le
    have u := (mem_Ico.mp v).2
    unfold low at u
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le r.ne').trans_lt u)
    omega
  let A := Ico 8 d
  have f : ∀ x ∈ S, x.log2 ∈ A := fun _ a => mem_Ico.mpr (g _ a).2
  unfold stock amount
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=A) f]
  apply le_trans (b:=∑ _b ∈ A, C)
  · apply sum_le_sum
    intro b v
    apply shellCap (mem_Ico.mp v).1
    intro x u
    obtain ⟨h,e⟩ := mem_filter.mp u
    rw [←e]
    exact row (g x h).1
  rw [sum_const,nsmul_eq_mul]
  have e : A.card ≤ d := by unfold A;rw [Nat.card_Ico];omega
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e)
    (by unfold C err SyracuseSmooth.C;positivity)

theorem slice (q : 2 ≤ m) (p : 2^(4*m) ≤ B) (a : 5000*m ≤ d) (r : 0<R) :
    bandMass B (budget d m R) (low d m) (high d m) ≤
      C/R + 2000*m*StreamCost.tail m + StreamRare.costAll m := by
  let t := 2000*m
  let L := low d m
  let N := high d m
  have l : L ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have w := telescope (by omega : 1≤m) p l (R*d) t
  have u := upper q p d
  have g := StreamRare.upper (by omega : 1≤m) a
  have v : 0 ≤ stock B (R*d*t) L := by unfold stock amount;exact sum_nonneg fun x _ => nonneg x
  have y : 0 < d := by omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R*d)
  have c : (R:ℝ)*d*(C/R)=d*C := by field_simp
  unfold fee at w
  unfold budget
  unfold t L N at *
  push_cast at w
  linarith only [w,u,v,c,mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ)≤R*d)]
#print axioms slice
end
end TimedStock
