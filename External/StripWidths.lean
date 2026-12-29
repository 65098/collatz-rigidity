-- Lean 4.30.0-rc2. A linear width for one forced digit block and a quadratic width for fixed mass.
import StripLaw
namespace StripWidths
open StripLaw StripRegular GuardRankNoise ActiveWalk SummitTree GuardSourceTower
open Classical GuardRankReal CrossScale Clock24
noncomputable section

def gap (h x : ℕ) := AdjacentSmall.gap x (h+1)
def Regular (h x : ℕ) := x∈DepthPool.pool h ∧ x∉except h
def front (h x : ℕ) (s : S) := MatchState (arm x (h+1)) (arm (x+1) (h+1)) s

theorem state {h x : ℕ} (v : Regular h x) :
    ∃ s, front h x s ∧ s.1=gap h x ∧ psi s≤1 ∧ 0<s.1 := by
  have z := Finset.mem_range.mp (GuardBloomCost.fitsPool h v.1)
  have b := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp v.1).1).1).2.1.1.2
  have j := StripIntercept.never (fun q => b.2 (q.mp b.1)) (h+1) (h+1)
  have u : good (arm x (h+1)) (arm (x+1) (h+1)) := by
    by_contra q;exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z,q⟩)
  obtain ⟨s,p,a,l⟩ := u
  refine ⟨s,p,(StripLaw.gap p).symm,a,?_⟩
  rcases l with rfl|l
  · rcases p with ⟨_,q⟩|⟨_,q⟩ <;> simp [arm,dead] at q <;> omega
  exact l

theorem short {s : S} (p : psi s≤1) : GuardRankReal.small s.1 s := by
  have a : amp s.2≤2^s.1 := by
    have d : 1≤(2:ℝ)^s.1*0.57^s.1 := by
      rw [← mul_pow];exact one_le_pow₀ (by norm_num)
    have u := mul_le_mul_of_nonneg_right d (by unfold amp;positivity : 0≤amp s.2)
    have b := mul_le_mul_of_nonneg_left p (by positivity : 0≤(2:ℝ)^s.1)
    unfold psi at b
    rw [← mul_assoc] at b;linarith
  have w := (Real.sqrt_le_iff.mp a).2
  rw [← pow_mul,mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num] at w
  have l : (s.2.natAbs:ℤ)≤4^s.1 := by exact_mod_cast w
  rw [Int.natCast_natAbs] at l
  exact ⟨le_rfl,abs_le.mp l⟩

theorem hole {h x : ℕ} (v : Regular h x) :
    ∃ r<2^(77*gap h x+4), ∀ y : ℕ, y%2^(h+1+(77*gap h x+4))=x+2^(h+1)*r →
      run y (h+1+(77*gap h x+4))=run (y+1) (h+1+(77*gap h x+4)) := by
  obtain ⟨s,p,e,f,_⟩ := state v
  have a := short f
  rw [e] at a
  obtain ⟨r,g,t⟩ := realise p (close a)
  refine ⟨r,g,?_⟩
  intro y l
  by_contra b
  have i := SummitResidue.project b
  rw [l] at i
  exact i (GuardRankNormal.meet t)

theorem scale (D : Budget) {s : S} (p : psi s≤1) (k : 0<s.1) :
    height D s≤(D.B+2)*level s := by
  have a : 1≤level s := by unfold level;exact_mod_cast k
  have c : live s≤1 := by unfold live;split <;> norm_num
  have u := mul_le_mul_of_nonneg_left c (by linarith [D.pos] : 0≤D.B)
  have b := mul_le_mul_of_nonneg_left a (by linarith [D.pos] : 0≤D.B)
  unfold height;linarith [D.capOne s]

theorem monotone (s : S) {i j : ℕ} (a : i≤j) :
    tree live j s ≤ tree live i s := by
  induction i generalizing j s with
  | zero => exact decay liveFalls _ _
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [tree,tree,mean,mean]
      linarith [ih (L s) (Nat.le_of_succ_le_succ a),ih (R s) (Nat.le_of_succ_le_succ a)]

theorem twoSided (D : Budget) {h x : ℕ} (v : Regular h x) (n : ℕ) :
    0<gap h x ∧
    (gap h x:ℝ) ≤ Real.sqrt ((gap h x:ℝ)^2+3*n)*portion h x n ∧
    (n.sqrt:ℝ)*portion h x n ≤ 29*(D.B+2)*gap h x := by
  obtain ⟨s,p,e,f,k⟩ := state v
  have z := Finset.mem_range.mp (GuardBloomCost.fitsPool h v.1)
  rw [exactPortion z p,← e]
  refine ⟨k,StripCubic.floorBound _ _,?_⟩
  by_cases b : 1≤n.sqrt
  · have u := mul_le_mul_of_nonneg_left (monotone s (Nat.sqrt_le' n))
      (Nat.cast_nonneg (α:=ℝ) n.sqrt)
    refine (u.trans (StripBurn.any D s _ b)).trans ?_
    rw [mul_assoc 29];exact mul_le_mul_of_nonneg_left (scale D f k) (by norm_num)
  rw [show n.sqrt=0 by omega,Nat.cast_zero,zero_mul]
  exact mul_nonneg (by linarith [D.pos]) (Nat.cast_nonneg _)

#print axioms hole
#print axioms twoSided
end
end StripWidths
