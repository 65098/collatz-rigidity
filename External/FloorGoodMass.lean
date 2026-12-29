import FloorGoodInjective
import FloorGoodHeight
import RecordSplit
import FloorGoodCylinder
import HarmonicLowerRow
import PeriodAtom

/-! Transfer a good prefix and its remaining density to a finite
family of actual Syracuse predecessors. -/
namespace FloorGoodMass
open Finset Q1Retention UnitWord UnitTail UnitBudget UnitBudgetWords HarmonicLower
open StreamEdge (rho)
open PeriodMoment
open scoped Classical
noncomputable section
variable {y z i j m : ℕ} {w : List ℕ}

theorem row (o : z%2=1) (a : z < 2^m) (l : j ≤ m) :
    rho j z ≤ z*(∑ x ∈ parents z m j, 1/(x:ℝ)) + (1/2:ℝ)^m := by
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
  have p : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  field_simp at main
  linarith only [main]

theorem endBound (v : y < 2^i) (l : 4*i+500 ≤ m) (p : w ∈ good 500 i) (a : legal y w) :
    endpoint y w < 2^m := by
  obtain ⟨r,s,t⟩ := shape 500 i w p
  have g := sub_nonneg.mp (gap a t).1
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at g
  have f : endpoint y w ≤ y*2^w.sum := by
    exact_mod_cast ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (endpoint y w))
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans g)
  apply lt_of_lt_of_le (f.trans_lt (Nat.mul_lt_mul_of_pos_right v (Nat.two_pow_pos _)))
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem point (v : y < 2^i) (l : 4*i+500 ≤ m) (p : w ∈ good 500 i)
    (a : legal y w) (o : endpoint y w%2=1) :
    kernel w (rho (k i)) y ≤
      y*(∑ x ∈ parents (endpoint y w) m (k i), 1/(x:ℝ)) + (1/2:ℝ)^m * kernel w (rho 0) y := by
  have r := row o (endBound v l p a) (show k i ≤ m by unfold k; omega)
  rw [kernel,kernel,if_pos a,if_pos a,PeriodPath.init,mul_one]
  apply le_trans (mul_le_mul_of_nonneg_left r (factor_pos ..).le)
  rw [mul_add,←mul_assoc,mul_comm _ ((1/2:ℝ)^m)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_nonneg.mp (gap a (shape 500 i w p).2.2).1) (by positivity)) _

theorem loss (y : ℕ) (l : 4*i+500 ≤ m) :
    (1/2:ℝ)^m * op (good 500 i) (rho 0) y ≤ 1/8 := by
  have d := UnitBudgetWords.bound (fun w hw => (shape 500 i w hw).1) 0 y
  rw [zero_add] at d
  apply le_trans (mul_le_mul_of_nonneg_left (d.trans (PeriodAtom.bound i y)) (by positivity))
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  have r := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+3 ≤ m)
  rw [pow_add] at r
  linarith only [r]

def sources (y i m : ℕ) :=
  (words y i).biUnion (fun w => parents (endpoint y w) m (k i))

theorem mem {b : ℕ} : b ∈ sources y i m ↔
    ∃ w ∈ good 500 i, legal y w ∧ b < 2^(11*m) ∧ b%2=1 ∧ S^[k i] b = endpoint y w := by
  simp [sources,words,parents,and_assoc]

theorem arrive {b : ℕ} (o : y%2=1) (a : b ∈ sources y i m) :
    S^[depth i] b = y := by
  obtain ⟨w,p,r,_,_,h⟩ := mem.mp a
  rw [depth,Function.iterate_add_apply,h]
  exact back o r (shape 500 i w p).1

theorem disjoint (o : y%2=1) (m : ℕ) :
    Set.PairwiseDisjoint (↑(words y i) : Set (List ℕ))
      (fun w => parents (endpoint y w) m (k i)) := by
  intro w hw u hu ne
  apply disjoint_left.mpr
  intro b hb hc
  exact ne (inj o hw hu ((mem_filter.mp hb).2.2.symm.trans (mem_filter.mp hc).2.2))

theorem sum_eq (y i j : ℕ) :
    op (good 500 i) (rho j) y = ∑ w ∈ words y i, kernel w (rho j) y := by
  unfold words op
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases t : legal y w <;> simp [kernel,t]

theorem transfer (o : y%2=1) (v : y < 2^i) (l : 4*i+500 ≤ m) :
    G 500 i y ≤ y*(∑ b ∈ sources y i m, 1/(b:ℝ)) +
      (1/2:ℝ)^m * op (good 500 i) (rho 0) y := by
  rw [G,sum_eq,sum_eq,sources,sum_biUnion (disjoint o m),mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  obtain ⟨p,a⟩ := mem_filter.mp hw
  exact point v l p a (endOdd o a)

theorem mass (o : y%2=1) (v : y < 2^i) (l : 4*i+500 ≤ m) (a : 1/4 ≤ G 500 i y) :
    1/(8*(y:ℝ)) ≤ ∑ b ∈ sources y i m, 1/(b:ℝ) := by
  have p : (0:ℝ) < y := by exact_mod_cast (show 0<y by omega)
  rw [div_le_iff₀ (by positivity)]
  linarith only [a,transfer o v l,loss y l]


theorem above {b x : ℕ} (o : y%2=1) (t : (b+4)*2^500 < y)
    (a : x ∈ sources y i m) (j : ℕ) (r : j ≤ depth i) : b < S^[j] x := by
  obtain ⟨w,p,l,_,_,h⟩ := mem.mp a
  by_cases d : j ≤ k i
  · apply FloorGoodHeight.source (k:=k i-j) t p l
    · rwa [←Function.iterate_add_apply,Nat.sub_add_cancel d]
    · unfold k; omega
  unfold depth at r
  let q := i+k i-j
  have z : legal y (w.take q ++ w.drop q) := by rwa [List.take_append_drop]
  obtain ⟨f,g⟩ := (RecordSplit.legal_append ..).mp z
  have u : (w.drop q).length = j-k i := by
    rw [List.length_drop,(shape 500 i w p).1]
    unfold q
    omega
  rw [show j=j-k i+k i by omega, Function.iterate_add_apply,h]
  have e := RecordSplit.endpoint_append y (w.take q) (w.drop q)
  rw [List.take_append_drop] at e
  rw [e,back (endOdd o f) g u]
  have v := FloorGoodHeight.take t p l (show q ≤ i by unfold q; omega)
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) v

#print axioms above
#print axioms row
#print axioms arrive
#print axioms transfer
#print axioms mass
end
end FloorGoodMass
