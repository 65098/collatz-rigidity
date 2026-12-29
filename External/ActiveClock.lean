-- Post-observation clocks may be chosen after seeing the entire orbit.
import ActiveExit
namespace ActiveClock
open Clock24 CrossScale GateTest AdjacentSmall OddCharge ActiveWalk SummitResidue
open Classical WordCover PrimitiveRoots
noncomputable section
def load (z : ℕ) : ℕ → ℝ
| 0 => 0
| i+1 => load z i + if run z i%2=0 then 0 else (run z i:ℝ)⁻¹

theorem factor {z : ℕ} (p : 0<z) (i : ℕ) (l : load z i≤2) :
    (top z i:ℝ)≤(1+load z i)*(base z i:ℝ) := by
  induction i with
  | zero => simp [load,top,base,run,odds]
  | succ i ih =>
    rw [load] at l ⊢
    rcases update z i with ⟨e,w,b⟩|⟨e,w,b⟩
    · rw [if_pos e,add_zero] at l
      rw [if_pos e,add_zero,w,b];exact ih l
    · rw [if_neg (by omega : ¬ run z i%2=0)] at l ⊢
      have u : 0<(run z i:ℝ) := by exact_mod_cast pos z i p
      have a : load z i≤2 := by linarith [inv_pos.mpr u]
      have h := ih a
      have q : (2:ℝ)^i ≤ 3*((run z i:ℝ)⁻¹)*(base z i:ℝ) := by
        have bnd := mul_le_mul_of_nonneg_right (show 1+load z i≤3 by linarith)
          (Nat.cast_nonneg (α:=ℝ) (base z i))
        rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀ u]
        unfold top at h;push_cast at h;exact h.trans bnd
      rw [w,b];push_cast;linarith

-- 'x' is the arm with fewer odd steps before the observation.
def light (K x y i j : ℕ) :=
  ∃ e : ℕ, top x i ≤ 3^e*base x i ∧ 2^j*3^(odds x i+e)<2^i*3^(odds y j+K)

theorem byLoad {K x y i j : ℕ} (p : 0<x) (l : load x i≤2)
    (q : 2^j*3^(odds x i+1)<2^i*3^(odds y j+K)) : light K x y i j := by
  refine ⟨1,?_,q⟩
  have m := (factor p i l).trans (mul_le_mul_of_nonneg_right (by linarith : 1+load x i≤3)
    (Nat.cast_nonneg (α:=ℝ) (base x i)))
  rw [pow_one];exact_mod_cast m

theorem separate {K x y i j : ℕ} (p : 0<x) (r : 3^K*x≤y) (l : light K x y i j) :
    run x i≠run y j := by
  rintro m
  obtain ⟨e,d,q⟩ := l
  unfold top base at d
  have b := ordered y j
  unfold top base at b
  have a := Nat.mul_le_mul_left (3^odds y j) r
  have t := Nat.mul_lt_mul_of_pos_right q p
  apply (not_le_of_gt t)
  calc
    _ = 2^i * (3^odds y j * (3^K*x)) := by rw [pow_add];ring
    _ ≤ 2^i * (2^j * run y j) := Nat.mul_le_mul_left _ (a.trans b)
    _ = 2^j * (2^i * run x i) := by rw [m];ring
    _ ≤ 2^j * (3^e * (3^odds x i*x)) := Nat.mul_le_mul_left _ d
    _ = _ := by rw [pow_add];ring

def caught (K t x : ℕ) :=
  Bad t x ∧ ∃ i j, run x (t+i)=run (x+1) (t+j) ∧
   (odds x t≤odds (x+1) t → light K (run x t) (run (x+1) t) i j) ∧
   (odds (x+1) t≤odds x t → light K (run (x+1) t) (run x t) j i)

theorem bound {K t x : ℕ} (p : 2^t≤x) (w : caught K t x) :
    active K t (x%2^t) := by
  obtain ⟨u,i,j,e,a,b⟩ := w
  constructor
  · exact fun v => u ((AdjacentLagExact.balancedMod x t).mpr (not_not.mpr v))
  rw [← ActiveExit.periodic]
  rw [shifted,shifted (x+1)] at e
  have g := lt_of_lt_of_le (Nat.two_pow_pos t) p
  unfold gap
  by_contra! h
  by_cases o : odds x t≤odds (x+1) t
  · have r := AdjacentBand.ratio (r:=K) p le_rfl (by omega) (by omega : x≤x+1) (by omega)
    exact separate (pos x t g) r (a o) e
  · have r := AdjacentBand.ratio (r:=K) p (by omega : x≤x+1) le_rfl le_rfl (by omega)
    exact separate (pos _ _ (by omega)) r (b (by omega)) e.symm
#print axioms byLoad
#print axioms bound
end
end ActiveClock
