-- Lean 4.30.0-rc2. Relative landing labels on a fixed digit class, compared to all surviving words.
import GuardDigitSharp
import IslandPortDigitLong
namespace GuardDigitSpread
open GuardDigitSharp GuardDigitIndex GuardDigitPhase IslandPortDigitLong
open GuardDigitRatio GuardMassReduce GuardMassDigit GuardMissEnergy GuardBloomCost GuardSourceTower
open ForestLiveRate ForestSmallFraction Finset Classical
noncomputable section
theorem one {P : Family} (s : ∀ j,P j⊆DepthPool.pool j) {d j w b : ℕ}
    (p : 0<d) (a : d+w≤j)
    {T : Finset ℕ} {r : ℝ} (u : ∀ y∈T, y∈word (pair P d) d b j ∧ near (scale w) y (r*value d j y)) :
    T.card ≤ (livePool (j-(d+w))).card := by
  let D := j-(d+w)+1
  let c := 2^(j-d+1)*b
  have t (y) (v : y∈T) :
      y=value d j y+c ∧ value d j y<c ∧ label w (value d j y) c r := by
    obtain ⟨g,e⟩ := u y v
    obtain ⟨m,h⟩ := mem_filter.mp g
    have z := Nat.mod_add_div y (2^(j-d+1))
    rw [h] at z
    have eq : y=value d j y+c := z.symm
    have f := (IslandPortDigitLong.source (s _ (mem_filter.mp m).1)).1
    have i : 1≤b := by
      rw [← h,Nat.le_div_iff_mul_le (by positivity),one_mul]
      exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j-d+1≤j)).trans f
    rw [show (y:ℝ)=(value d j y:ℝ)+c by exact_mod_cast eq] at e
    exact ⟨eq,(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.le_mul_of_pos_right _ i),e⟩
  have distance {y z} (m : y∈T) (n : z∈T) : z-y<2^D := by
    obtain ⟨e,h,b⟩ := t y m
    obtain ⟨f,g,v⟩ := t z n
    have o := GuardDigitSharp.close h g (Nat.mod_lt _ (Nat.two_pow_pos (j-d+1))) (by omega) b v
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

theorem count {P : Family} (s : ∀ j,P j⊆DepthPool.pool j) {d j w b : ℕ}
    (p : 0<d) (a : d+w≤j)
    {T : Finset ℕ} {Z : Finset ℝ}
    (u : ∀ y∈T, y∈word (pair P d) d b j ∧ ∃ r∈Z, near (scale w) y (r*value d j y)) :
    T.card ≤ Z.card*(livePool (j-(d+w))).card := by
  let F := fun r => T.filter fun (y : ℕ) => near (scale w) y (r*value d j y)
  have t : T⊆Z.biUnion F := by
    intro y h
    obtain ⟨r,v,e⟩ := (u y h).2
    exact mem_biUnion.mpr ⟨r,v,mem_filter.mpr ⟨h,e⟩⟩
  apply ((card_le_card t).trans card_biUnion_le).trans
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun r _ => GuardDigitSpread.one s (b:=b) (r:=r) p a fun y h =>
    ⟨(u y (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
theorem raw : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    {d j w b : ℕ} (_ : 0<d) (_ : d+w≤j/2)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ ∃ r∈Z, near (scale w) y (r*value d j y)) →
    2^(d+w)*fraction U j ≤ C*Z.card := by
  obtain ⟨C,c,h⟩ := GuardDigitIndex.compare
  refine ⟨C,c,?_⟩
  intro P U s d j w b p a Z u
  have t := GuardDigitSpread.count s p (a.trans (Nat.div_le_self _ _)) u
  have g : (2:ℝ)^(d+w)*(U j).card ≤ C*Z.card*(livePool j).card := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t) (by positivity : (0:ℝ)≤2^(d+w))).trans
    rw [Nat.cast_mul,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h _ _ a) (Nat.cast_nonneg _)).trans_eq (by ring)
  unfold fraction
  rw [← mul_div_assoc]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) g
theorem bounds {P : Family} (s : ∀ i,P i⊆DepthPool.pool i) {d j y w : ℕ} {r : ℝ}
    (p : y∈pair P d j) (t : near (scale w) y (r*value d j y)) : band d r := by
  obtain ⟨u,h,k⟩ := mem_filter.mp p
  let x := value d j y
  have bx : (2:ℝ)^(j-d)≤x := by exact_mod_cast (source (s _ k)).1
  have ax : (x:ℝ)<2^(j-d+1) := by exact_mod_cast mem_range.mp (fitsPool _ (s _ k))
  have by0 : (2:ℝ)^j≤y := by exact_mod_cast (source (s _ u)).1
  have ay : (y:ℝ)<2^(j+1) := by exact_mod_cast mem_range.mp (fitsPool _ (s _ u))

  rw [pow_succ] at ax ay
  have pos : 0<(x:ℝ) := lt_of_lt_of_le (by positivity : 0<(2:ℝ)^(j-d)) bx
  have f : (2:ℝ)^d*2^(j-d)=2^j := by rw [← pow_add,Nat.add_sub_of_le h]
  have a : 1≤scale w := one_le_pow₀ (by norm_num)
  have G {b c : ℝ} (v : near (scale w) b c) : b≤2*c := by
    by_contra! n
    have k : 0≤c := by
      by_contra! u
      have l : 0≤b+c := by linarith [v.1,v.2]
      linarith only [v.1,u,mul_le_mul_of_nonneg_left (by linarith : c≤b) (by linarith : 0≤scale w)]
    linarith only [v.1,mul_lt_mul_of_pos_left n (by linarith : 0<scale w),mul_le_mul_of_nonneg_right a k]
  change near (scale w) y (r*x) at t
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [mul_le_mul_of_nonneg_left ax.le (by positivity : (0:ℝ)≤2^d),G t,by0,f]
  apply le_of_mul_le_mul_right _ pos
  linarith only [mul_le_mul_of_nonneg_left bx (by positivity : (0:ℝ)≤2^d),
    G (b:=r*x) (c:=y) ⟨t.2,t.1⟩,ay,f]
theorem relative : ∃ C : ℝ, 0<C ∧ ∀ {P U : Family} (_ : ∀ j,P j⊆DepthPool.pool j)
    {d j w b : ℕ} (_ : 0<d) (_ : d+w≤j/2)
    {Z : Finset ℝ}, (∀ y∈U j, y∈word (pair P d) d b j ∧ ∃ r∈Z, GuardDigitSharp.hit w d j y r) →
    2^(d+w)*fraction U j ≤ C*Z.card := by
  obtain ⟨C,c,h⟩ := raw
  refine ⟨C*10,by positivity,?_⟩
  intro P U s d j w b p a Z u
  choose F g using list d
  have k : ((Z.biUnion F).card:ℝ) ≤ Z.card*(10:ℝ) := by
    exact_mod_cast (card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ 10 (fun r _ => (g r).1)).trans_eq (smul_eq_mul ..)))
  apply le_trans (h (U:=U) s (b:=b) (Z:=Z.biUnion F) p a ?_)
  · exact (mul_le_mul_of_nonneg_left k c.le).trans_eq (by ring)
  intro y m
  obtain ⟨e,r,i,t,v,z⟩ := u y m
  exact ⟨e,t,mem_biUnion.mpr ⟨r,i,(g r).2 _ (GuardDigitSpread.bounds s (mem_filter.mp e).1 v) z⟩,v⟩
#print axioms GuardDigitSpread.bounds
#print axioms GuardDigitSpread.relative
end
end GuardDigitSpread
