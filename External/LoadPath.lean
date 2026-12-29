import RapidGoal
namespace LoadPath
open Finset Classical CrossScale Clock24 FloorVisits RapidCut RapidBudget RapidScale
open TimedClock RapidSites GuardClockTail
noncomputable section
variable {M n x t i j z H u b : ℕ}

def gap (n : ℕ) := 2000*bottom n
def toll (n : ℕ) := 12061+gap n
def drift (n : ℕ) := RapidClock.error n+gap n

/-- One witness suffices simultaneously for all lower thresholds in the band. -/
def pass (M x : ℕ) := ∃ b ∈ levels (bits M), ∃ j,
    200*j ≤ 969*bits M ∧ Landing (2^b) x (run x j) j ∧
    LandingBudget.spent x j b ≤ 12061 ∧
    (∃ i ≤ 1000*b, run x (j+i) ≤ (bits M)^12)

theorem certify (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M))
    (l : b ∈ levels (bits M)) (s : x ∈ Ico M (2*M))
    (e : x ∉ PortResidualMask.blocked (bits M)) (c : cheap x b)
    (f : ∀ j, Landing (2^b) x (run x j) j → run x j ∉ RapidLocal.lost (index (bits M)) b) :
    pass M x := by
  obtain ⟨j,d,y,z,_⟩ := track p a l s e c
  obtain ⟨i,m,t⟩ := RapidLocal.down (mem_Icc.mp z).2 (f j y)
  obtain ⟨w,v,r⟩ := c
  have eq : j=w := by
    rcases lt_trichotomy j w with q|q|q
    · exact ((v.2.2 j q).not_ge y.2.1).elim
    · exact q
    · exact ((y.2.2 w q).not_ge v.2.1).elim
  subst w
  exact ⟨b,l,j,d,y,r,i,m,by rw [shifted];exact t.trans (high h)⟩

theorem lower (g : Landing H x z t) : 3^odds x t*x ≤ 2^t*z := by
  have h := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at h
  rwa [g.1] at h

theorem suffix (p : 0<H) (g : Landing H x z i) :
    3^odds x i ≤ 2^i ∧ 2^i*z ≤ 3^odds x i*x + 2^i*i := by
  constructor
  · by_cases w : i=0
    · simp [w,odds]
    have a := g.2.2 0 (by omega)
    rw [run] at a
    apply Nat.le_of_mul_le_mul_right _ (show 0<x by omega)
    exact (lower g).trans (Nat.mul_le_mul_left _ (g.2.1.trans a.le))
  · have r := GuardPeakClock.loss (a:=H) (y:=x) i (fun j l => (g.2.2 j l).le)
    rw [g.1] at r
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*H by omega)
    rw [mul_add]
    apply r.trans
    apply Nat.add_le_add_left
    have u := Competition.oddsBound x i
    exact (Nat.mul_le_mul u (Nat.mul_le_mul_left _ (show z ≤ 3*H by have := g.2.1;omega))).trans_eq
      (by ring)

theorem join (p : 0<H) (g : Landing H x z (j+i))
    (y : Landing (2^b) x (run x j) j) (r : LandingBudget.spent x j b ≤ 12061) :
    2^(j+i)*z ≤ 3^odds x (j+i)*x + 2^(j+i)*(12061+i) := by
  have q : Landing H (run x j) z i := by
    refine ⟨by rw [←shifted];exact g.1,g.2.1,?_⟩
    intro l w
    rw [←shifted]
    exact g.2.2 _ (by omega)
  obtain ⟨u,v⟩ := suffix p q
  have d := LandingBudget.line (K:=12061) y le_rfl (by norm_num;exact r)
  rw [ChargeLanding.splitOdds,pow_add 3,pow_add 2]
  linarith only [Nat.mul_le_mul_left (2^j) v,
    Nat.mul_le_mul_left (3^odds (run x j) i) d,Nat.mul_le_mul_left (2^j*12061) u]

theorem deviation (d : |dev x j| ≤ RapidClock.error n) (a : i ≤ gap n) :
    |dev x (j+i)| ≤ drift n := by
  have e : dev x (j+i) = dev x j + dev (run x j) i := by
    unfold dev;rw [ChargeLanding.splitOdds];push_cast;ring
  have q : (odds (run x j) i:ℝ) ≤ i := by exact_mod_cast Competition.oddsBound ..
  have r : |dev (run x j) i| ≤ (i:ℝ) := by
    unfold dev
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (odds (run x j) i)]
  rw [e,drift,Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add d (r.trans (Nat.cast_le.mpr a)))

theorem control (p : 0<M) (a : 2^60 ≤ bits M) (s : x ∈ Ico M (2*M))
    (e : x ∉ PortResidualMask.blocked (bits M)) (f : pass M x)
    (lo : (bits M)^12 ≤ H) (hi : H ≤ 2^bottom (bits M)) (g : Landing H x z t) :
    |dev x t| ≤ drift (bits M) ∧ 2^t*z ≤ 3^odds x t*x + 2^t*toll (bits M) := by
  obtain ⟨b,l,j,d,y,r,i,w,v⟩ := f
  obtain ⟨lb,ub⟩ := mem_Icc.mp l
  have m : j ≤ t := le_of_not_gt fun h => (y.2.2 t h).not_ge
    ((g.1.le.trans g.2.1).trans (hi.trans (Nat.pow_le_pow_right (by decide) lb)))
  have u : t ≤ j+i := le_of_not_gt fun h => (g.2.2 (j+i) h).not_ge (v.trans lo)
  have q := RapidBudget.room a
  have o := RapidClock.clock ((mem_Ico.mp s).2.le.trans (size p).1) e lb (by omega) y (by omega)
  have h : 0 < H := (pow_pos (show 0<bits M by omega) _).trans_le lo
  obtain ⟨v',rfl⟩ := Nat.exists_eq_add_of_le m
  have k' : v' ≤ gap (bits M) := by unfold gap;omega
  exact ⟨deviation o k',(join h g y r).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left k' _)) _)⟩
#print axioms control
end
end LoadPath
