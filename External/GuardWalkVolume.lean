-- Lean 4.30.0-rc2. Survival is comparable to g/(g+1+floor sqrt n) on regular prefixes.
import GuardWalkLinear
import StripLaw
import ForestMassGrid
namespace GuardWalkVolume
open ActiveWalk StripLaw GuardRankNoise Classical
noncomputable section

def curve (g n : ℕ) : ℝ := (g:ℝ)/(g+1+n.sqrt:ℝ)

theorem dec {i j : ℕ} (l : i≤j) (s : S) : tree live j s≤tree live i s := by
  induction i generalizing j s with
  | zero => exact decay liveFalls j s
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [tree,tree,mean,mean];linarith [ih (j:=j) (by omega) (L s),ih (j:=j) (by omega) (R s)]

theorem low (s : S) (n : ℕ) : curve s.1 n≤2*tree live n s := by
  have a : Real.sqrt ((level s)^2+3*n) ≤ 2*(level s+1+n.sqrt) := by
    have f : (n:ℝ)≤(n.sqrt+1:ℝ)*(n.sqrt+1) := by exact_mod_cast (Nat.lt_succ_sqrt n).le
    have p : 0≤level s := Nat.cast_nonneg _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg p (Nat.cast_nonneg (α:=ℝ) n.sqrt)]
  unfold curve;rw [div_le_iff₀ (by positivity)]
  change level s≤2*tree live n s*(level s+1+n.sqrt)
  exact (StripCubic.floorBound n s).trans ((mul_le_mul_of_nonneg_right a
    (nonneg livePos n s)).trans (le_of_eq (by ring)))

def factor (D : Budget) := 2+29*(2+D.B)
theorem high (D : Budget) (s : S) (q : psi s≤1) (v : s=dead ∨ 0<s.1) (n : ℕ) :
    tree live n s≤factor D*curve s.1 n := by
  have f : tree live n s≤live s := decay liveFalls n s
  rcases v with rfl|p
  · simpa [curve,live,dead] using f
  have a : 1≤level s := by unfold level;exact_mod_cast p
  have t : live s≤1 := by unfold live;split <;> norm_num
  have z : height D s≤(2+D.B)*level s := by
    unfold height
    have c := D.capOne s
    nlinarith only [q,c,a,mul_le_mul_of_nonneg_left t (by linarith [D.pos] : 0≤D.B),
      mul_le_mul_of_nonneg_left a (by linarith [D.pos] : 0≤D.B)]
  have e : (n.sqrt:ℝ)*tree live n s≤29*((2+D.B)*level s) := by
    by_cases l : n.sqrt=0
    · rw [l,Nat.cast_zero,zero_mul]
      have := D.pos;have : 0<level s := by linarith
      positivity
    have h := dec (show n.sqrt^2≤n by rw [pow_two];exact Nat.sqrt_le n) s
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
      ((GuardWalkBurn.start D _ (by omega) s).trans (mul_le_mul_of_nonneg_left z (by norm_num)))
  unfold curve factor
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  change tree live n s*(level s+1+n.sqrt)≤(2+29*(2+D.B))*level s
  nlinarith only [e,mul_le_mul_of_nonneg_right (f.trans t)
    (show 0≤level s+1 by linarith),a]

theorem sandwich (D : Budget) {h x : ℕ} (l : x<2^(h+1)) (a : x∉except h) (n : ℕ) :
    curve (AdjacentSmall.gap x (h+1)) n≤2*portion h x n ∧
    portion h x n≤factor D*curve (AdjacentSmall.gap x (h+1)) n := by
  have e : StripRegular.good (arm x (h+1)) (arm (x+1) (h+1)) := by
    by_contra v;exact a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,v⟩)
  obtain ⟨s,p,q,v⟩ := e
  rw [StripLaw.gap p,exactPortion l p]
  exact ⟨low s n,high D s q v n⟩
#print axioms sandwich
end
end GuardWalkVolume
