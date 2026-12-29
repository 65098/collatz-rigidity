-- Lean 4.30.0-rc2. A short block of genuine returns inside the same earliest lane.
import StripReturn
namespace StripReturnLane
open IslandPortThin IslandPortEarliestFee IslandPortLateFee GuardSourceTower ForestFast
open Filter Classical GateTest GuardBloomBands IslandPortSubgrid IslandPortOnline
open ForestWindow
noncomputable section

def mark (K : ℕ → ℕ → ℕ → ℕ) (T : ℕ → ℕ) := long T (fast K)
def repeatSet (K : ℕ → ℕ → ℕ → ℕ) (T f q : ℕ → ℕ) (j : ℕ) :=
  (mark K T j).filter (StripReturn.many (mark K T) f q j)

variable {K : ℕ → ℕ → ℕ → ℕ} {T f q : ℕ → ℕ}
theorem same {i x y k : ℕ} (a : Monotone T) (p : x∈low base 0 i)
    (v : y%2^(i+1)=x) (z : y%2^(k+1)∈mark K T k) :
    i≤k ∧ y%2^(k+1)∈lane T (fast K) i x k := by
  obtain ⟨t,h,l,g,u⟩ := Finset.mem_filter.mp z
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l))] at u
  have b : i≤h := by
    by_contra! r
    have p0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp p).2)
    have e : h∈visits base i x := by
      rw [← v]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r,?_⟩
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ r.le))]
      exact u
    simp [p0] at e
  have m := b.trans l
  exact ⟨m,Finset.mem_filter.mpr ⟨t,(a b).trans g,by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ m)),v]⟩⟩

theorem recent {i x j y : ℕ} (a : Monotone T) (p : x∈low base 0 i)
    (v : y∈lane T (repeatSet K T f q) i x j) :
    ∃ n, StripReturn.edge f n≤j ∧ j<StripReturn.edge f (n+1) ∧
      q n < ((Finset.Ico (StripReturn.edge f n) j).filter
        fun k => i≤k ∧ y%2^(k+1)∈lane T (fast K) i x k).card := by
  obtain ⟨l,_,r⟩ := Finset.mem_filter.mp v
  obtain ⟨_,n,g,h,c⟩ := Finset.mem_filter.mp l
  refine ⟨n,g,h,c.trans_le (Finset.card_le_card ?_)⟩
  intro k u
  obtain ⟨d,e⟩ := Finset.mem_filter.mp u
  unfold StripReturn.band at e
  split at e
  next w =>
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨w.1,Finset.mem_range.mp d⟩,same a p r e⟩
  simp at e

def bound (K : ℕ → ℕ → ℕ → ℕ) (T f q : ℕ → ℕ) (R : ℝ) :=
  ∀ i x H, x∈low base 0 i → amount (lane T (repeatSet K T f q)) i x H ≤ R*StripStopping.fee i x

theorem control (a : Monotone T) (u : StrictMono f) (b : ∀ n, 1≤f n)
    (s : Summable (StripReturn.cost f q)) {R : ℝ} (c : 0≤R) (g : bound K T f q R) :
    Summable (mass (long T base)) := by
  have sub : ∀ j, mark K T j ⊆ DepthPool.pool j := fun j =>
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have v := StripReturn.paid sub u b s
  have t := ForestLane.paid (S:=repeatSet K T f q) a c g
  apply Summable.of_nonneg_of_le (fun j => by unfold mass;positivity) _
    ((ForestFast.paid K).add (v.add t))
  intro j
  have d : long T base j ⊆ removed K j ∪ (StripReturn.few (mark K T) f q j ∪
      long T (repeatSet K T f q) j) := by
    intro y l
    obtain ⟨w,z⟩ := Finset.mem_filter.mp l
    by_cases h : y∈removed K j
    · exact Finset.mem_union_left _ h
    have m : y∈mark K T j := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp w).1,h⟩,z⟩
    apply Finset.mem_union_right
    by_cases e : StripReturn.many (mark K T) f q j y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,e⟩,z⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,e⟩)
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card d).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)))) (by positivity)

theorem sufficient (a : Monotone T) (u : StrictMono f) (b : ∀ n, 1≤f n)
    (s : Summable (StripReturn.cost f q)) {R C : ℝ} (r : 0≤R) (c : 0≤C)
    (v : bound K T f q R) (A w : ℕ)
    (z : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) →
      ∀ x∈rest (removed K) T h, ∃ t<2^w,
        ForestRatio.score (rest (removed K) T) A (h+w) (x+2^(h+1)*t) (T h) ≤ C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra l
  have g := ForestWindowGrid.forced ⟨x,p,l⟩ (ForestFast.paid K) (control a u b s r v) A w c
  obtain ⟨k,e,h,m,d,t⟩ := (z.and_eventually g).exists
  obtain ⟨B,D,S,I,J,_,o,y⟩ := t 64 le_rfl (by decide)
  obtain ⟨z0,f0,_⟩ := ForestPredict.avoid o ∅ (by simp)
  obtain ⟨t0,n0,g0⟩ := e h m d z0 (y z0 f0).1
  exact (y z0 f0).2 t0 n0 |>.not_ge g0

theorem cubic : StrictMono (fun n : ℕ => (n+1)^3) ∧
    (∀ n : ℕ, 1≤(n+1)^3) ∧ Summable (StripReturn.cost (fun n => (n+1)^3) id) := by
  refine ⟨fun i j h => Nat.pow_lt_pow_left (Nat.succ_lt_succ h) (by decide),fun n => by
    exact Nat.one_le_pow _ _ (by omega),?_⟩
  have e : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply e.congr
  intro n
  unfold StripReturn.cost
  simp only [id,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  field_simp

#print axioms recent
#print axioms control
#print axioms sufficient
#print axioms cubic
end
end StripReturnLane
