-- Lean 4.30.0-rc2. No rotation predicate in the statement of forced.
import StripGrid
import StripMinimum
namespace StripTower
open StripMesh GateTest GuardArmStrip Filter CollatzGoal
noncomputable section

def last (h : ℕ) := 2^(h+7) + width (2^(h+7))
def level : ℕ → ℕ
  | 0 => 0
  | n+1 => last (level n)
def count (h : ℕ) : ℝ := ∑ i ∈ Finset.range (h+1), LeakSeries.term i
def portion (h : ℕ) : ℝ := count (last h) - count h
def test (T L h : ℕ) := mass T L (last h+1) - mass T L (h+1)

theorem inc (h : ℕ) : h<last h := by
  have := Nat.lt_two_pow_self (n:=h+7)
  unfold last;omega

theorem grows (n : ℕ) : n ≤ level n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans_lt (inc _)

theorem mono : Monotone count := by
  intro i j v
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : i+1≤j+1))
    (fun _ _ _ => by unfold LeakSeries.term;positivity)

theorem relation (k d : ℕ) : count (k+d) = count k + band k d := by
  unfold count band
  rw [show k+d+1=k+1+d by omega,Finset.sum_range_add]

theorem enclosed (h : ℕ) :
    ∃ k, h≤k ∧ Good k ∧ k+width k≤last h ∧ band k (width k)≤portion h := by
  obtain ⟨k,u,v,a⟩ := StripGrid.bounded h
  have b : k+width k≤last h := by
    have := Nat.pow_le_pow_right (by decide : 0<2) v
    unfold last width;omega
  refine ⟨k,u,a,b,?_⟩
  unfold portion
  linarith [relation k (width k),mono b,mono u]

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ h in atTop, ε ≤ portion h := by
  obtain ⟨ε,p,e⟩ := StripMesh.forced bad
  obtain ⟨H,t⟩ := eventually_atTop.mp e
  refine ⟨ε,p,?_⟩
  filter_upwards [eventually_ge_atTop H] with h l
  obtain ⟨k,r,a,_,v⟩ := enclosed h
  exact (t k (l.trans r) a).trans v

theorem stable (h : ℕ) :
    ∀ᶠ T in atTop, ∀ L, test T L h = portion h := by
  filter_upwards [same (h+1),same (last h+1)] with T a b L
  unfold test;rw [a L,b L];rfl

theorem necessary (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ h in atTop, ∀ᶠ T in atTop, ∀ L,
      23*last h < 5*T ∧ ε ≤ test T L h := by
  obtain ⟨ε,p,a⟩ := forced bad
  refine ⟨ε,p,?_⟩
  filter_upwards [a] with h u
  filter_upwards [stable h,eventually_ge_atTop (23*last h+1)] with T e l L
  exact ⟨by omega,by rwa [e L]⟩

theorem criterion : FinalBound ↔ ∀ ε : ℝ, 0<ε → ∃ᶠ h in atTop,
    ∃ᶠ T in atTop, ∃ L, 23*last h < 5*T ∧ test T L h < ε := by
  rw [← CollatzGoal.criterion]
  constructor
  · intro all ε p
    apply Eventually.frequently
    filter_upwards with h
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (23*last h+1)] with T l
    obtain ⟨L,z⟩ := (extinct all T).exists
    have b : mass T L (last h+1) ≤ total T L :=
      StripRoot.monotone T L (by omega)
    have a : 0≤mass T L (h+1) := Finset.sum_nonneg (fun _ _ => by positivity)
    refine ⟨L,by omega,?_⟩
    unfold test;linarith
  · intro small x u
    by_contra e
    obtain ⟨ε,p,a⟩ := necessary ⟨x,u,e⟩
    obtain ⟨_,f,g⟩ := ((small ε p).and_eventually a).exists
    obtain ⟨_,⟨L,_,v⟩,w⟩ := (f.and_eventually g).exists
    exact (w L).2.not_gt v

theorem linear (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ n in atTop, ε*n ≤ count (level n) := by
  obtain ⟨ε,p,a⟩ := forced bad
  obtain ⟨H,t⟩ := eventually_atTop.mp a
  have s (m : ℕ) : ε*m ≤ count (level (H+m)) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,mul_zero]
      exact Finset.sum_nonneg (fun i _ => by unfold LeakSeries.term;positivity)
    | succ m ih =>
      have r := t (level (H+m)) ((Nat.le_add_right H _).trans (grows _))
      unfold portion at r
      rw [← Nat.add_assoc,level,Nat.cast_succ]
      linarith
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*H)] with n v
  have b := s (n-H)
  rw [Nat.add_sub_of_le (by omega)] at b
  have f : (n:ℝ) ≤ 2*((n-H:ℕ):ℝ) := by exact_mod_cast (by omega : n≤2*(n-H))
  linarith [mul_le_mul_of_nonneg_left f p.le]

theorem average : FinalBound ↔ ∀ ε : ℝ, 0<ε → ∃ᶠ n in atTop,
    ∃ᶠ T in atTop, ∃ L, 23*level n<5*T ∧ mass T L (level n+1) < ε*n := by
  rw [← CollatzGoal.criterion]
  constructor
  · intro all ε p
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n u
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (23*level n+1)] with T l
    obtain ⟨L,z⟩ := (extinct all T).exists
    have b : mass T L (level n+1)≤total T L := StripRoot.monotone T L (by omega)
    exact ⟨L,by omega,(b.trans z.le).trans_lt (by have : 0<n := u; positivity)⟩
  · intro small x u
    by_contra e
    obtain ⟨ε,p,g⟩ := linear ⟨x,u,e⟩
    obtain ⟨n,f,b⟩ := ((small ε p).and_eventually g).exists
    obtain ⟨T,⟨L,_,v⟩,w⟩ := (f.and_eventually (same (level n+1))).exists
    rw [w L] at v
    exact b.not_gt v

#print axioms enclosed
#print axioms necessary
#print axioms criterion
#print axioms linear
#print axioms average
end
end StripTower
