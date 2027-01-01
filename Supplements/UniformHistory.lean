import HistoryCycle
import HarmonicThin
import HarmonicUpper
import TurnDeadline
namespace UniformHistory
open Finset HarmonicUpper CrossScale Clock24 Q1Retention
noncomputable section
def spent (B : Finset ℕ) (j : ℕ) :=
  ∑ b ∈ B, weight b j / (b:ℝ) / (3*(S^[j] b:ℝ)+1)

theorem difference (B : Finset ℕ) (j : ℕ) :
    HarmonicUpper.retained B j - HarmonicUpper.retained B (j+1) = spent B j := by
  rw [HarmonicUpper.retained,HarmonicUpper.retained,←sum_sub_distrib,spent]
  apply sum_congr rfl
  intro b _
  rw [show weight b (j+1) = weight b j * w (S^[j] b) from prod_range_succ _ _,w]
  ring

theorem identity (B : Finset ℕ) (n : ℕ) :
    (∑ b ∈ B, (1:ℝ)/b) = HarmonicUpper.retained B n + ∑ j ∈ range n, spent B j := by
  simp_rw [←difference]
  rw [sum_range_sub']
  have e : HarmonicUpper.retained B 0 = ∑ b ∈ B, (1:ℝ)/b := by simp [HarmonicUpper.retained,weight]
  linarith

theorem cycleTest : HistoryCycle.bounded ↔ PeriodScan.cycles := by
  refine ⟨HistoryCycle.cycles,?_⟩
  intro c x p o v d l e
  obtain ⟨t,a,b⟩ := Q1Retention.reach x p d
  obtain ⟨i,r⟩ := c x p t (l.trans_le a) (b.trans e)
  obtain ⟨u,h,g⟩ := Q1Retention.reach x p (d*i)
  have f : i≤u := (Nat.le_mul_of_pos_left _ l).trans h
  rw [HarmonicThin.multiple e] at g
  have y : run x u=1 ∨ run x u=2 := by
    rw [← Nat.add_sub_of_le f,shifted,r]
    exact GuardImpostor.pair _
  omega
#print axioms difference
#print axioms identity
#print axioms cycleTest
end
end UniformHistory
