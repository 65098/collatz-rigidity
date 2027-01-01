import FloorTopSaving
import ScaleBad

namespace MarginalAudit
open Classical Finset Filter Topology FloorTopLaw FloorForce
open Q3ShellCount GateTest CollatzResearch

theorem count (N : ℕ) : (badPrefix N:ℝ) =
    ∑ t ∈ range N, if NetBad.E t then (1:ℝ) else 0 := by
  rw [← NetBad.count, NetCount.num, sum_boole]

theorem exactAvg {h d i : ℕ} (a : d≤h) (b : i<2^d) :
    avg (bad h) h d i =
      ((badPrefix ((2^d+i+1)*2^(h-d)):ℝ)-badPrefix ((2^d+i)*2^(h-d)))/(2:ℝ)^(h-d) := by
  rw [count,count,Nat.add_mul,one_mul,sum_range_add,add_sub_cancel_left,avg]
  congr 1
  apply sum_congr rfl
  intro t l
  have x : (2^d+i)*2^(h-d)+t ∈ box h := by
    have e := mem_range.mp l
    have u := Nat.mul_le_mul_right (2^(h-d)) b
    rw [Nat.succ_eq_add_one,add_mul,one_mul,←pow_add,Nat.add_sub_of_le a] at u
    rw [box,mem_Ico,pow_succ,add_mul,←pow_add,Nat.add_sub_of_le a]
    omega
  have p : 0 < (2^d+i)*2^(h-d)+t := by positivity
  simp [value,FloorBitsPrefix.bit,bad,NetBad.E,x,p]

theorem ratioScaled (d k : ℕ) (p : 0<k) :
    Tendsto (fun h : ℕ => (badPrefix (k*2^(h-d)):ℝ)/(2:ℝ)^(h-d))
      atTop (𝓝 ((k:ℝ)*ScaleBad.density)) := by
  have t : Tendsto (fun h : ℕ => k*2^(h-d)) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n+d)] with h l
    exact (show n≤h-d by omega).trans (Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_left _ p))
  apply ((ScaleBad.exactRate.comp t).const_mul (k:ℝ)).congr
  intro h
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem marginal (d i : ℕ) (b : i<2^d) :
    Tendsto (fun h => avg (bad h) h d i) atTop (𝓝 ScaleBad.density) := by
  have u := (ratioScaled d (2^d+i+1) (by positivity)).sub
    (ratioScaled d (2^d+i) (by positivity))
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_left] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop d] with h a
  rw [exactAvg a b,sub_div]

theorem oneLaw : Law bad 1 ScaleBad.density ↔
    Tendsto (fun h => pair (bad h) h 1 0 1) atTop (𝓝 (ScaleBad.density^2)) := by
  refine ⟨fun g => g.2 0 (by decide) 1 (by decide) (by decide), fun g => ⟨marginal 1,?_⟩⟩
  intro i hi j hj e
  rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by norm_num at hi hj;omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  apply g.congr
  intro h
  unfold pair
  congr 1
  apply sum_congr rfl
  intro t _
  exact mul_comm _ _

theorem saving (q : Tendsto (fun h => pair (bad h) h 1 0 1) atTop
    (𝓝 (ScaleBad.density^2))) : FloorTopHalf.Test ↔ ∀ x, 0<x → Converges x :=
  FloorTopHalf.savingCriterion (oneLaw.mpr q)
#print axioms count
#print axioms exactAvg
#print axioms ratioScaled
#print axioms marginal
#print axioms oneLaw
#print axioms saving
end MarginalAudit
