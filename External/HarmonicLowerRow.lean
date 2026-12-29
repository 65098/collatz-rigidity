import RecordShare
import RecordTree
import UnitUniform

/-! Uniform height truncation of a single harmonic predecessor row. -/
namespace HarmonicLower
open Finset Q1Retention PeriodMoment UnitUniform RecordEncode UnitWord UnitBudgetWords StreamEdge
noncomputable section

theorem height {x : ℕ} (o : x%2=1) (j : ℕ) :
    x ≤ 2^(word x j).sum * S^[j] x := by
  induction j with
  | zero => simp [word]
  | succ j ih =>
    have e := (digit_spec (PeriodSpine.oddIter (by omega) o j)).2
    rw [word,List.sum_cons,pow_add,mul_comm (2^digit _),mul_assoc,
      Function.iterate_succ_apply',e]
    exact ih.trans (Nat.mul_le_mul_left _ (by omega))

theorem tail {A : Finset (List ℕ)} {m j : ℕ} (l : j ≤ m)
    (a : ∀ w ∈ A, w.length=j ∧ (∀ d ∈ w, 0 < d) ∧ 10*m < w.sum) (z : ℕ) :
    op A (rho 0) z ≤ (1/2:ℝ)^m := by
  have t := UnitTail.moment (A:=A) (j:=j)
    (fun w hw => ⟨(a w hw).1,(a w hw).2.1⟩) (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
  rw [show (3/2:ℝ)/(2-3/2)=3 by norm_num] at t
  let C := (3:ℝ)^m*(2/3)^(10*m)
  calc
    _ ≤ ∑ w ∈ A, C * ((3/2:ℝ)/2)^w.sum := by
      apply sum_le_sum
      intro w hw
      obtain ⟨len,_,high⟩ := a w hw
      rw [kernel]
      split
      · rw [PeriodPath.init,mul_one,factor,len]
        have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
          (by norm_num : (2/3:ℝ) ≤ 1) high.le
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) l) e
            (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ (3/2/2)^w.sum))
        rw [mul_assoc,← mul_pow (2/3:ℝ),show (2/3:ℝ)*(3/2/2)=1/2 by norm_num,
          div_pow,one_pow]
        exact le_of_eq (by ring)
      · unfold C; positivity
    _ = C * ∑ w ∈ A, ((3/2:ℝ)/2)^w.sum := (mul_sum ..).symm
    _ ≤ C * 3^m := mul_le_mul_of_nonneg_left
      (t.trans (pow_le_pow_right₀ (by norm_num) l)) (by unfold C; positivity)
    _ ≤ _ := by
      unfold C
      rw [pow_mul,←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

def parents (z m j : ℕ) :=
  (range (2^(11*m))).filter fun x => x%2=1 ∧ S^[j] x=z

theorem spill {z m j : ℕ} {B : Finset ℕ} (l : j ≤ m) (a : z < 2^m)
    (u : ∀ b ∈ B, b%2=1 ∧ S^[j] b=z ∧ 2^(11*m) ≤ b) :
    (∑ b ∈ B, weight b j / b) ≤ (1/2:ℝ)^m / z := by
  let W := fun b => word b j
  have e : ∀ b ∈ B, endpoint z (W b) = b := by
    intro b hb
    obtain ⟨o,p,_⟩ := u b hb
    rw [←p]
    exact (decode_word o j).1
  have d : Set.InjOn W B := by
    intro b hb c hc f
    exact (e b hb).symm.trans ((congrArg (endpoint z) f).trans (e c hc))
  have t := tail (A:=B.image W) l (by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨o,p,q⟩ := u b hb
    refine ⟨RecordEncode.length b j,RecordEncode.positive o j,?_⟩
    by_contra! r
    have v := height o j
    rw [p] at v
    have g := (q.trans v).trans_lt (Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _))
    rw [←pow_add] at g
    exact g.not_ge (Nat.pow_le_pow_right (by decide) (show (W b).sum+m ≤ 11*m by omega))) z
  rw [op,sum_image d] at t
  apply le_trans _ (div_le_div_of_nonneg_right t (by positivity))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro b hb
  obtain ⟨o,p,_⟩ := u b hb
  rw [←p]
  exact actual o j

theorem row {z m j : ℕ} (o : z%2=1) (u : ¬ 3 ∣ z) (a : z < 2^m)
    (b : (1/2:ℝ)^m ≤ eta/2) (l : j ≤ m) :
    eta/(2*(z:ℝ)) ≤ ∑ x ∈ parents z m j, 1/(x:ℝ) := by
  have main : (∑ y ∈ ({z} : Finset ℕ), v j y) ≤
      (∑ x ∈ parents z m j, 1/(x:ℝ)) + (1/2:ℝ)^m/z := by
    apply RecordTree.bound (by simpa using o)
    intro B hB
    simp only [mem_singleton] at hB
    rw [←sum_filter_add_sum_filter_not B (fun x => x < 2^(11*m))]
    apply add_le_add
    · have s : B.filter (fun x => x < 2^(11*m)) ⊆ parents z m j := by
        intro x hx
        obtain ⟨hx,r⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_range.mpr r,hB x hx⟩
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => by positivity))
      apply sum_le_sum
      intro x hx
      have e := RecordShare.monotone (hB x (mem_filter.mp hx).1).1 (Nat.zero_le j)
      rw [show weight x 0 = 1 by simp [weight]] at e
      exact div_le_div_of_nonneg_right e (by positivity)
    · apply spill l a
      intro x hx
      obtain ⟨hx,r⟩ := mem_filter.mp hx
      exact ⟨(hB x hx).1,(hB x hx).2,le_of_not_gt r⟩
  rw [sum_singleton,v] at main
  have p := UnitUniform.floor j z (by omega)
  have g := div_le_div_of_nonneg_right p (by positivity : (0:ℝ) ≤ z)
  have r := div_le_div_of_nonneg_right b (by positivity : (0:ℝ) ≤ z)
  rw [show eta/(2*(z:ℝ)) = eta/2/z by ring]
  linarith only [g,main,r,show eta/2/(z:ℝ) + eta/2/z = eta/z by ring]

#print axioms row
#print axioms spill
end
end HarmonicLower
