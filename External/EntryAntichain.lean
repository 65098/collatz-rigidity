import HarmonicLowerRow
import ShellHarmonicHeight

/-! Synchronize an antichain of off-spine entries at a common odd clock. -/
namespace EntryAntichain
open Finset Q1Retention PeriodPropagation UnitUniform CrossScale Filter Topology
open RecordShare (enters)
open HarmonicLower (parents)

def good (x i : ℕ) (A : Finset ℕ) (t : ℕ → ℕ) : Prop :=
  (∀ b ∈ A, b%2=1 ∧ ¬3∣b ∧ 0<t b ∧ enters x b i (t b)) ∧
    ∀ b ∈ A, ∀ c ∈ A, b ≠ c → ∀ j : ℕ, S^[j] b ≠ c

variable {x b c i j m : ℕ} {A : Finset ℕ} {t : ℕ → ℕ}

theorem extend (h : enters x b i j) (p : 0<j) (l : j≤m)
    (e : S^[m-j] c=b) : enters x c i m := by
  have s (k : ℕ) (u : m-j≤k) : S^[k] c=S^[k-(m-j)] b := by
    rw [←e,←Function.iterate_add_apply,Nat.sub_add_cancel u]
  constructor
  · rw [s m (by omega),show m-(m-j)=j by omega,h.1]
  intro k r l' d
  by_cases v : m-j≤k
  · rw [s k v] at d
    exact h.2 (k-(m-j)) (by omega) l' d
  apply h.2 0 p (m-j-k+l')
  change b = _
  rw [Function.iterate_add_apply,←d,←Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega : k ≤ m-j),e]

theorem disjoint (a : good x i A t) (m : ℕ) :
    (A:Set ℕ).PairwiseDisjoint (fun b => parents b m (m-t b)) := by
  intro b hb c hc ne
  apply disjoint_left.mpr
  intro z u v
  have g := (mem_filter.mp u).2.2
  have h := (mem_filter.mp v).2.2
  rcases le_total (m-t b) (m-t c) with l|l
  · apply a.2 b hb c hc ne (m-t c-(m-t b))
    rw [←congrArg (S^[m-t c-(m-t b)]) g,←Function.iterate_add_apply,Nat.sub_add_cancel l,h]
  apply a.2 c hc b hb ne.symm (m-t b-(m-t c))
  rw [←congrArg (S^[m-t b-(m-t c)]) h,←Function.iterate_add_apply,Nat.sub_add_cancel l,g]

theorem finite (o : x%2=1) (g : Function.Injective (run x)) (a : good x i A t)
    (h : ∀ b ∈ A, b<2^m ∧ t b ≤ m) (p : (1/2:ℝ)^m ≤ eta/2) :
    ∃ B : Finset ℕ, (∀ c ∈ B, c%2=1 ∧ c<2^(11*m) ∧ enters x c i m) ∧
      saved*(eta/2)*(∑ b ∈ A, 1/(b:ℝ)) ≤ ∑ c ∈ B, weight c m / c := by
  let B := A.biUnion (fun b => parents b m (m-t b))
  have u (c : ℕ) (hc : c ∈ B) : c%2=1 ∧ c<2^(11*m) ∧ enters x c i m := by
    obtain ⟨b,hb,w⟩ := mem_biUnion.mp hc
    obtain ⟨l,d,e⟩ := mem_filter.mp w
    obtain ⟨_,_,r,f⟩ := a.1 b hb
    exact ⟨d,mem_range.mp l,extend f r (h b hb).2 e⟩
  refine ⟨B,u,?_⟩
  apply le_trans (b:=saved*(∑ c ∈ B, 1/(c:ℝ)))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ saved_pos.le
    unfold B
    rw [sum_biUnion (disjoint a m),mul_sum]
    apply sum_le_sum
    intro b hb
    obtain ⟨d,z,_⟩ := a.1 b hb
    rw [show eta/2 * (1/(b:ℝ)) = eta/(2*b) by ring]
    exact HarmonicLower.row d z (h b hb).1 p (Nat.sub_le _ _)
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  obtain ⟨d,_,e⟩ := u c hc
  obtain ⟨k,_,v⟩ := reach x (by omega) i
  have w := (FloorRepeat.injShift x k).mp g
  rw [v] at w
  have r := ShellHarmonicHeight.injective (by omega : 0<c) e.1 w
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (UnitEntryBudget.bounds d r m).1 (by positivity)

theorem eventually (o : x%2=1) (g : Function.Injective (run x)) (a : good x i A t) :
    ∀ᶠ m : ℕ in atTop, ∃ B : Finset ℕ, (∀ c ∈ B, c%2=1 ∧ c<2^(11*m) ∧ enters x c i m) ∧
      saved*(eta/2)*(∑ b ∈ A, 1/(b:ℝ)) ≤ ∑ c ∈ B, weight c m / c := by
  have w := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (A.sup id),eventually_ge_atTop (A.sup t),
    w.eventually (gt_mem_nhds (half_pos eta_pos))] with m l r e
  apply finite o g a _ (le_of_lt e)
  intro b hb
  exact ⟨((le_sup (f:=id) hb).trans l).trans_lt Nat.lt_two_pow_self,(le_sup hb).trans r⟩

#print axioms extend
#print axioms finite
#print axioms eventually
end EntryAntichain
