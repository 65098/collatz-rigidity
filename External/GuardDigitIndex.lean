-- Lean 4.30.0-rc2. Relative landing labels on a fixed digit class, compared to all surviving words.
import GuardDigitRatio
import IslandPortDigitLong
namespace GuardDigitIndex
open GuardDigitRatio GuardMassReduce GuardMassDigit GuardMissEnergy GuardBloomCost GuardSourceTower
open ForestLiveRate ForestSmallFraction Finset Classical
noncomputable section
def value (d j y : ℕ) := y%2^(j-d+1)
def tag (d j L y : ℕ) (r : ℝ) := Label L (y-value d j y) (value d j y) r
theorem one {P : Family} (s : ∀ j,P j⊆DepthPool.pool j) {d j w b L : ℕ}
    (p : 0<d) (a : d+w≤j) (l : StripLandingCell.floor (w+5)≤L)
    {T : Finset ℕ} {r : ℝ} (u : ∀ y∈T, y∈word (pair P d) d b j ∧ tag d j L y r) :
    T.card ≤ (livePool (j-(d+w))).card := by
  let D := j-(d+w)+1
  let c := 2^(j-d+1)*b
  have t (y) (v : y∈T) :
      y=value d j y+c ∧ value d j y<c ∧ Label L c (value d j y) r := by
    obtain ⟨g,e⟩ := u y v
    obtain ⟨m,h⟩ := mem_filter.mp g
    have z := Nat.mod_add_div y (2^(j-d+1))
    rw [h] at z
    have eq : y=value d j y+c := z.symm
    have f := (IslandPortDigitLong.source (s _ (mem_filter.mp m).1)).1
    have i : 1≤b := by
      rw [← h,Nat.le_div_iff_mul_le (by positivity),one_mul]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-d+1≤j)).trans f
    unfold tag at e
    rw [show y-value d j y=c by omega] at e
    exact ⟨eq,(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.le_mul_of_pos_right _ i),e⟩
  have distance {y z} (m : y∈T) (n : z∈T) : z-y<2^D := by
    obtain ⟨e,h,b⟩ := t y m
    obtain ⟨f,g,v⟩ := t z n
    have o := GuardDigitRatio.close l h g (Nat.mod_lt _ (Nat.two_pow_pos (j-d+1))) (by omega) b v
    rw [show j-d+1-w=D by unfold D;omega] at o
    omega
  apply card_le_card_of_injOn (fun y => y%2^D)
  · intro y v
    have q := (IslandPortDigitLong.source (s j (mem_filter.mp (mem_filter.mp (u y v).1).1).1)).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      SummitResidue.project (StripIntercept.never (fun e => q.2 (e.mp q.1)) _ _)⟩
  intro y m z n h
  change y%2^D=z%2^D at h
  rcases lt_trichotomy y z with b|b|b
  · exact ((distance m n).not_ge (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' b.le).mp h))).elim
  · exact b
  exact ((distance n m).not_ge (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' b.le).mp h.symm))).elim

theorem count {P : Family} (s : ∀ j,P j⊆DepthPool.pool j) {d j w b L : ℕ}
    (p : 0<d) (a : d+w≤j) (l : StripLandingCell.floor (w+5)≤L)
    {T : Finset ℕ} {Z : Finset ℝ}
    (u : ∀ y∈T, y∈word (pair P d) d b j ∧ ∃ r∈Z, tag d j L y r) :
    T.card ≤ Z.card*(livePool (j-(d+w))).card := by
  let F := fun r => T.filter fun y => tag d j L y r
  have t : T⊆Z.biUnion F := by
    intro y h
    obtain ⟨r,v,e⟩ := (u y h).2
    exact mem_biUnion.mpr ⟨r,v,mem_filter.mpr ⟨h,e⟩⟩
  apply ((card_le_card t).trans card_biUnion_le).trans
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun r _ => one s (b:=b) (r:=r) p a l fun y h =>
    ⟨(u y (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
theorem compare : ∃ C : ℝ, 0<C ∧ ∀ j t : ℕ, t≤j/2 →
    (2:ℝ)^t*(livePool (j-t)).card ≤ C*(livePool j).card := by
  obtain ⟨C,c,h⟩ := ForestLiveRate.bound
  refine ⟨16*C+1,by positivity,fun j t m => ?_⟩
  have f := ForestDepthRate.scale m
  have z := ForestLiveFloor.bound j
  have g : mass livePool (j-t) ≤ (16*C+1)*mass livePool j := by
    apply le_of_mul_le_mul_right _ (show 0<1+(j.sqrt:ℝ) by positivity)
    have r := mul_le_mul_of_nonneg_left f (show 0≤mass livePool (j-t) by unfold mass;positivity)
    linarith only [r,h (j-t),mul_le_mul_of_nonneg_left z (by positivity : 0≤2*C),z]
  unfold mass at g
  rw [show (2:ℝ)^(j+1) = 2^t*2^(j-t+1) by rw [← pow_add,show t+(j-t+1)=j+1 by omega],
    ← mul_div_assoc,← div_div,div_le_div_iff_of_pos_right (by positivity),
    le_div_iff₀' (by positivity)] at g
  exact g

theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    {d j w b L : ℕ} (_ : 0<d) (_ : d+w≤j/2) (_ : StripLandingCell.floor (w+5)≤L)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ ∃ r∈Z, tag d j L y r) →
    2^(d+w)*fraction U j ≤ C*Z.card := by
  obtain ⟨C,c,h⟩ := compare
  refine ⟨C,c,?_⟩
  intro P U s d j w b L p a l Z u
  have t := count s p (a.trans (Nat.div_le_self _ _)) l u
  have g : (2:ℝ)^(d+w)*(U j).card ≤ C*Z.card*(livePool j).card := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (by positivity : (0:ℝ)≤2^(d+w))).trans
    rw [Nat.cast_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h _ _ a) (Nat.cast_nonneg _)).trans_eq (by ring)
  unfold fraction
  rw [← mul_div_assoc]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) g
#print axioms count
#print axioms relative
end
end GuardDigitIndex
