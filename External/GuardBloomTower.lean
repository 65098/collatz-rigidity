-- Lean 4.30.0-rc2. Real boundary mass forces growth on explicit tower intervals.
import GuardBloomRate
import StripTower
namespace GuardBloomTower
open GuardBloomWindow GuardSourceTower GuardBloomCost StripClockCost StripActive StripSigned
open DepthPool GuardRunStack GateTest Filter Classical
noncomputable section

def discarded (h : ℕ) := loss h + rate (occurred K 0) h + rate (occurred K 1) h +
    rate (many 0) h + rate (many 1) h
theorem paid : Summable discarded :=
  (((lossPaid.add (StripSigned.paid 0)).add (StripSigned.paid 1)).add
    (DepthPool.paid 0)).add (DepthPool.paid 1)

theorem split (P Q : ℕ → ℕ → Prop) (h : ℕ) :
    rate P h ≤ rate Q h + rate (fun j x => P j x ∧ ¬Q j x) h := by
  simp only [rate,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast GuardRunPack.split (P h) (Q h) (2*2^h)

theorem point (h : ℕ) : LeakSeries.term h ≤ discarded h + 2*mass pool h := by
  let A := fun j x => keep j x ∧ ¬occurred K 0 j x
  let B := fun j x => A j x ∧ ¬occurred K 1 j x
  let C := fun j x => B j x ∧ ¬many 0 j x
  let D := fun j x => C j x ∧ ¬many 1 j x
  have e : rate D h = 2*mass pool h := by
    unfold D C B A mass pool SafeSources.pool SourceDensity.pool rate Safe
    rw [GuardArmWalk.asSum,pow_succ]
    simp [WordCover.bit,Finset.filter_filter,and_assoc]
    field_simp
  rw [← e];unfold discarded D C B A
  linarith only [partition h,split keep (occurred K 0) h,split A (occurred K 1) h,
    split B (many 0) h,split C (many 1) h]

def bound : ℝ := ∑' h, discarded h
theorem compare {i j : ℕ} (l : i≤j) :
    StripTower.count j - StripTower.count i ≤ bound + 2*(M (j+1)-M (i+1)) := by
  have q (f : ℕ → ℝ) : (∑ h∈Finset.range (j+1),f h)-(∑ h∈Finset.range (i+1),f h)=
      ∑ h∈Finset.Ico (i+1) (j+1), f h := (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ l)).symm
  unfold StripTower.count M total
  rw [q,q]
  apply (Finset.sum_le_sum (fun h _ => point h)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (paid.sum_le_tsum _ (fun _ _ => by unfold discarded loss rate;positivity)) le_rfl

def atRank (i : ℕ) := StripTower.level i+1
theorem rankMono : StrictMono StripTower.level :=
  strictMono_nat_of_lt_succ fun _ => StripTower.inc _

theorem increments (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ i in atTop, ∀ n : ℕ,
      ε*n ≤ bound + 2*(M (atRank (i+n))-M (atRank i)) := by
  obtain ⟨ε,p,v⟩ := StripTower.forced bad
  obtain ⟨N,u⟩ := eventually_atTop.mp v
  refine ⟨ε,p,?_⟩
  filter_upwards [eventually_ge_atTop N] with i g n
  apply le_trans _ (compare (rankMono.monotone (Nat.le_add_right i n)))
  induction n with
  | zero => simp
  | succ n ih =>
    have w := u (StripTower.level (i+n)) ((g.trans (Nat.le_add_right _ _)).trans (StripTower.grows _))
    unfold StripTower.portion at w
    rw [← Nat.add_assoc,StripTower.level,Nat.cast_succ];linarith
#print axioms point
#print axioms compare
#print axioms increments
end
end GuardBloomTower
