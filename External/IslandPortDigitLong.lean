-- Lean 4.30.0-rc2. A common digit creates two arrays with a common multiplier index.
import GuardMassCube
import IslandPortLowShare
namespace IslandPortDigitLong
open GuardMassDigit GuardMassReduce GuardMassCube GuardSourceTower GuardMissEnergy
open IslandPortLowShare IslandLadderMass GuardRunStack CrossScale Clock24 GateTest
open Finset Classical Filter
noncomputable section
variable (P : Family)
def trimmed (j : ℕ) := (P j).filter (Long j)
def reject (j : ℕ) := (P j).filter fun x => ¬Long j x
theorem source {j y : ℕ} (v : y∈DepthPool.pool j) : 2^j≤y ∧ OrbitWindows.Boundary y := by
  have a := (mem_filter.mp (mem_filter.mp (mem_filter.mp v).1).1).2
  exact a.1.1
theorem paid (s : ∀ j,P j ⊆ DepthPool.pool j) : Summable (mass (reject P)) := by
  apply Summable.of_norm_bounded_eventually IslandLadderMass.paid
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2^24)] with j a
  have b : reject P j ⊆ (range (2*2^j)).filter (exceptional j) := by
    intro y m
    obtain ⟨u,l⟩ := mem_filter.mp m
    have v := s j u
    refine mem_filter.mpr ⟨by rw [← pow_succ'];exact GuardBloomCost.fitsPool _ v,?_⟩
    by_contra h
    exact l (fun _ w _ z => IslandPortLowWork.far a (source v).1 h w z)
  unfold mass rate
  rw [Real.norm_of_nonneg (by positivity),StripLaw.count]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card b)) (by positivity : (0:ℝ)≤2^(j+1))).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem retain (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P) : ¬Small (trimmed P) := by
  have r : Small (reject P) := by
    intro ε e
    have v : ∀ j, 0≤mass (reject P) j := fun _ => by unfold mass;positivity
    exact ⟨_,tsum_nonneg v,fun q T _ => ((paid P s).sum_le_tsum T (fun i _ => v i)).trans
      (le_add_of_nonneg_right (by positivity : 0≤ε*q))⟩
  intro h
  apply p
  apply GuardMassReduce.mono _ (join h r)
  intro j y m
  by_cases l : Long j y
  · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨m,l⟩)

def digitAt (D b a : ℕ) := b%2^(D-a)
def out (z i c : ℕ) := run z i + 3^odds z i*c
def row (h i z c : ℕ) :=
  Converges (out z i c) ∧ ¬Converges (out (z+1) i c) ∧
    ∀ t≤2*h+1-i, ∀ n, run (run (out z i c) t) n≤2^(h/10) →
      h<odds (run (out z i c) t) n

theorem rows (s : ∀ j,P j ⊆ DepthPool.pool j) {T : Finset ℕ} {b j y : ℕ}
    (m : y∈word (pattern (trimmed P) T) (T.sup id) b j) :
    let D := T.sup id
    let i := j-D+1
    let z := y%2^i
    ∀ a∈T, row (j-a) i z (digitAt D b a) := by
  intro D i z a ha
  obtain ⟨v,e⟩ := mem_filter.mp m
  obtain ⟨u,h⟩ := (mem_filter.mp v).2 a ha
  obtain ⟨t,g⟩ := mem_filter.mp h
  obtain ⟨_,l,r⟩ := source (s _ t)
  have w : a≤D := le_sup (f:=id) ha
  have k : D≤j := Finset.sup_le fun _ h => ((mem_filter.mp v).2 _ h).1
  have eq : y%2^(j-a+1)=z+2^i*digitAt D b a := by
    rw [show j-a+1=i+(D-a) by unfold i;omega,pow_add,Nat.mod_mul]
    change y/2^i=b at e
    rw [e];rfl
  have o : run (y%2^(j-a+1)) i=out z i (digitAt D b a) := by rw [eq];exact (DeepFork.shadow ..).2
  have q : run (y%2^(j-a+1)+1) i=out (z+1) i (digitAt D b a) := by
    rw [eq,add_right_comm];exact (DeepFork.shadow ..).2
  unfold row
  rw [← o,← q]
  refine ⟨(WordCover.reach _ _).mp l,fun h => r ((WordCover.reach _ _).mpr h),?_⟩
  intro t c n
  rw [← shifted _ i t]
  exact g (i+t) (by unfold i at *;omega) n

theorem forced (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P) (W n : ℕ) :
    ∃ T, Cube W n T ∧ T.card=2^n ∧ ∃ b<2^(T.sup id),
      ¬Small (word (pattern (trimmed P) T) (T.sup id) b) :=
  GuardMassCube.forced _ (fun j => (filter_subset _ _).trans (s j)) (retain P s p) W n
#print axioms rows
#print axioms forced
end
end IslandPortDigitLong
