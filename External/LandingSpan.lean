import LandingDeviation

namespace LandingSpan
open Classical CrossScale Clock24 Finset FloorVisits GuardClockTail TernaryBand
open LandingDeviation DensityLanding LandingSupport IslandPortRatioRelayFiber
open DensityDescent PortResidualMask
noncomputable section
variable {x y z v s b t u : ℕ}

theorem separate (a : Band s x) (c : Band s y)
    (l : Landing (2^b) x z t) (r : Landing (2^b) y v u)
    (wide : 2*t ≤ z) (low : 2^(b-1) ≤ z) :
    2^t * 3^odds y u ≤ 12 * 2^u * 3^odds x t := by
  have p := (GuardPackSpace.line l rfl).2
  have q := (GuardPackSpace.line r rfl).1
  have h := Competition.oddsBound x t
  have w := Nat.mul_le_mul_left (2^t) (show 2*odds x t ≤ z by omega)
  have m : v ≤ 2*z := by
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at j
    have := r.2.1
    omega
  have f : x ≤ 3*y := a.2.le.trans (by rw [pow_succ'];exact Nat.mul_le_mul_left _ c.1)
  have A : 2^t*z ≤ 6*3^odds x t*y := by
    linarith only [p,w,Nat.mul_le_mul_left (3^odds x t) f]
  have B : 3^odds y u*y ≤ 2^u*(2*z) := q.trans (Nat.mul_le_mul_left _ m)
  apply Nat.le_of_mul_le_mul_right _ ((Nat.pow_pos (by decide : 0 < 3)).trans_le c.1)
  linarith only [Nat.mul_le_mul_left (2^t) B,Nat.mul_le_mul_left (2*2^u) A]

def span (s : ℕ) := 10*error s + 50

theorem near (p : 2^t * 3^odds y u ≤ 12 * 2^u * 3^odds x t)
    (a : |dev x t| ≤ error s) (c : |dev y u| ≤ error s) :
    t < u + span s := by
  have g := (abs_le.mp a).2
  have h := (abs_le.mp c).1
  unfold dev at g h
  have f : 2*odds x t ≤ t+error s := by
    exact_mod_cast (show 2*(odds x t:ℝ) ≤ t+(error s:ℝ) by linarith only [g])
  have j : u ≤ 2*odds y u+error s := by
    exact_mod_cast (show (u:ℝ) ≤ 2*(odds y u:ℝ)+(error s:ℝ) by linarith only [h])
  by_contra! e
  unfold span at e
  let m := (t-u-4)/5
  have d : odds x t ≤ odds y u+3*m := by unfold m; omega
  have w : u+4+5*m ≤ t := by unfold m;omega
  have k : 3^(3*m) ≤ 2^(5*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have L := Nat.pow_le_pow_right (by decide : 0 < 2) w
  have R := Nat.pow_le_pow_right (by decide : 0 < 3) d
  rw [pow_add,pow_add] at L
  rw [pow_add] at R
  have M := R.trans (Nat.mul_le_mul_left _ k)
  linarith only [p,Nat.mul_le_mul_right (3^odds y u) L,
    Nat.mul_le_mul_left (12*2^u) M,show 0 < 2^u * 3^odds y u * 2^(5*m) by positivity]

def times (s b : ℕ) := (range (steps (bits s))).filter fun t =>
  ∃ y, Band s y ∧ y ∉ blocked (bits s) ∧
    ∃ z, 2^(b-1) ≤ z ∧ Landing (2^b) y z t

theorem bounded (a : 2^40 ≤ s) (u : b ∈ levels s) : (times s b).card ≤ span s := by
  rcases (times s b).eq_empty_or_nonempty with e|v
  · simp [e]
  let j := (times s b).min' v
  obtain ⟨l,y,c,g,z,w,r⟩ := mem_filter.mp (show j ∈ times s b from min'_mem _ v)
  obtain ⟨lo,hi⟩ := mem_Icc.mp u
  have bnd {i y z : ℕ} (i1 : i ∈ range (steps (bits s))) (Y : Band s y)
      (good : y ∉ blocked (bits s)) (land : Landing (2^b) y z i) :
      |dev y i| ≤ error s := by
    have m := mem_range.mp i1
    unfold steps at m
    exact clock a lo hi (Y.2.trans (width s).1).le good land (by omega)
  have sub : times s b ⊆ Ico j (j+span s) := by
    intro i I
    obtain ⟨k,x,X,G,v,V,L⟩ := mem_filter.mp I
    have q := mem_range.mp k
    have Z := LandingLinear.wide a lo
    exact mem_Ico.mpr ⟨min'_le _ _ I,near (separate X c L r (by omega) V)
      (bnd k X G L) (bnd l c g r)⟩
  exact (card_le_card sub).trans (by simp)
#print axioms bounded
end
end LandingSpan
