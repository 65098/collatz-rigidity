import OrbitTurn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TurnPath

def phase (N x : ℕ) := Real.log (((N : ℝ)+x)/N) / Real.log 2
def alpha := Real.log 3 / Real.log 2
def point (N i x : ℕ) := (N : ℝ) *
  Real.exp (Int.fract (phase N x + i * alpha) * Real.log 2)
def path (N i x : ℕ) := ⌊point N i x⌋₊

private theorem logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem phase_mem {N x : ℕ} (hx : x<N) : phase N x ∈ Set.Ico (0:ℝ) 1 := by
  have l : (x:ℝ)<N := by exact_mod_cast hx
  have p : (0:ℝ)<N := lt_of_le_of_lt (Nat.cast_nonneg _) l
  have u : 1 ≤ ((N:ℝ)+x)/N := (le_div_iff₀ p).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) x])
  have v : ((N:ℝ)+x)/N < 2 := (div_lt_iff₀ p).mpr (by linarith)
  exact ⟨div_nonneg (Real.log_nonneg u) logPos.le,
    (div_lt_one logPos).mpr (Real.log_lt_log (by linarith) v)⟩

theorem unphase {N y : ℕ} (hy : y<N) :
    (N:ℝ)*Real.exp (phase N y * Real.log 2) = (N:ℝ)+y := by
  have p : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold phase
  rw [div_mul_cancel₀ _ logPos.ne',Real.exp_log (by positivity),mul_div_cancel₀ _ p.ne']

theorem start {N x : ℕ} (hx : x<N) : path N 0 x=N+x := by
  unfold path point
  rw [Nat.cast_zero,zero_mul,add_zero,Int.fract_eq_self.mpr (phase_mem hx),unphase hx,
    ← Nat.cast_add,Nat.floor_natCast]

theorem inside {N x : ℕ} (i : ℕ) (hx : x<N) : N≤path N i x ∧ path N i x<2*N := by
  have p : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let t := phase N x + i*alpha
  have u : 1 ≤ Real.exp (Int.fract t * Real.log 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (Int.fract_nonneg _) logPos.le)
  have v : Real.exp (Int.fract t * Real.log 2) < 2 :=
    (Real.exp_lt_exp.mpr (mul_lt_of_lt_one_left logPos (Int.fract_lt_one t))).trans_eq
      (Real.exp_log (by norm_num))
  unfold path point
  refine ⟨Nat.le_floor (le_mul_of_one_le_right p.le u), (Nat.floor_lt (by positivity)).mpr ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ)]
  exact mul_lt_mul_of_pos_left v p

private theorem fracAdd (a b : ℝ) :
    Int.fract (a+Int.fract b) = Int.fract (a+b) := by
  change Int.fract (a+(b-↑⌊b⌋)) = _
  rw [← add_sub_assoc, Int.fract_sub_intCast]

private theorem wrap (u v : ℝ) (a : 0≤u+v) (b : u+v<2) :
    let E := Real.exp (Int.fract (u+v) * Real.log 2)
    let A := Real.exp (u*Real.log 2)*Real.exp (v*Real.log 2)
    E=A ∨ E=A/2 := by
  dsimp only
  rw [← Real.exp_add, ← add_mul]
  by_cases h : u+v<1
  · left;rw [Int.fract_eq_self.mpr ⟨a,h⟩]
  · right
    rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,
      sub_mul,one_mul,Real.exp_sub,Real.exp_log (by norm_num)]

theorem point_step (N i x : ℕ) :
    2*point N (i+1) x = 3*point N i x ∨ 4*point N (i+1) x = 3*point N i x := by
  have a : 1 < alpha := (one_lt_div logPos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have b : alpha < 2 := by
    apply (div_lt_iff₀ logPos).mpr
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let u := phase N x + i * alpha
  have z : Int.fract (phase N x + (↑(i+1 : ℕ) : ℝ) * alpha) =
      Int.fract (Int.fract u + (alpha-1)) := by
    rw [← add_sub_assoc,Int.fract_sub_one,add_comm (Int.fract u),fracAdd,add_comm alpha]
    congr 1
    unfold u
    push_cast
    ring
  have f : Real.exp ((alpha-1)*Real.log 2) = 3/2 := by
    unfold alpha
    rw [sub_mul,one_mul,div_mul_cancel₀ _ logPos.ne',Real.exp_sub,
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
  have r := wrap (Int.fract u) (alpha-1) (by linarith [Int.fract_nonneg u])
    (by linarith [Int.fract_lt_one u])
  dsimp only at r
  rw [f] at r
  unfold point
  rw [z]
  change 2*((N:ℝ)*_) = 3*((N:ℝ)*Real.exp (Int.fract u*Real.log 2)) ∨
    4*((N:ℝ)*_) = 3*((N:ℝ)*Real.exp (Int.fract u*Real.log 2))
  rcases r with h|h
  · left;rw [h];ring
  · right;rw [h];ring

private theorem rounded (N i x : ℕ) :
    (path N i x:ℝ) ≤ point N i x ∧ point N i x < (path N i x:ℝ)+1 :=
  ⟨Nat.floor_le (by unfold point;positivity), Nat.lt_floor_add_one _⟩

theorem step {N x : ℕ} (i : ℕ) (_hx : x<N) : OrbitTurn.Link (path N i x) (path N (i+1) x) := by
  obtain ⟨p,q⟩ := rounded N i x
  obtain ⟨r,s⟩ := rounded N (i+1) x
  rcases point_step N i x with e|e
  · left
    have u : 2*path N (i+1) x < 3*path N i x+3 := by exact_mod_cast
      (show 2*(path N (i+1) x:ℝ) < 3*(path N i x:ℝ)+3 by linarith)
    have v : 3*path N i x < 2*path N (i+1) x+2 := by exact_mod_cast
      (show 3*(path N i x:ℝ) < 2*(path N (i+1) x:ℝ)+2 by linarith)
    omega
  · right
    have u : 4*path N (i+1) x < 3*path N i x+3 := by exact_mod_cast
      (show 4*(path N (i+1) x:ℝ) < 3*(path N i x:ℝ)+3 by linarith)
    have v : 3*path N i x < 4*path N (i+1) x+4 := by exact_mod_cast
      (show 3*(path N i x:ℝ) < 4*(path N (i+1) x:ℝ)+4 by linarith)
    omega

private def scale (i : ℕ) := Real.exp (Int.fract (i*alpha)*Real.log 2)

private theorem branches {N x : ℕ} (i : ℕ) (hx : x<N) :
    point N i x = ((N:ℝ)+x)*scale i ∨ point N i x = ((N:ℝ)+x)*(scale i/2) := by
  obtain ⟨p,q⟩ := phase_mem hx
  have r := wrap (phase N x) (Int.fract (i*alpha))
    (add_nonneg p (Int.fract_nonneg _)) (by linarith [Int.fract_lt_one (i*alpha)])
  dsimp only at r
  rw [fracAdd] at r
  unfold point scale
  rcases r with h|h
  · left;rw [h,← mul_assoc,unphase hx]
  · right;rw [h,← unphase hx];ring

private theorem apart {N i x z : ℕ} {s : ℝ} (h : 1≤2*s)
    (p : point N i x=((N:ℝ)+x)*s) (q : point N i z=((N:ℝ)+z)*s)
    (l : x<z) (e : x%2=z%2) : path N i x≠path N i z := by
  intro same
  have b : (x:ℝ)+2≤z := by exact_mod_cast (show x+2≤z by omega)
  have g := mul_le_mul_of_nonneg_right b (show 0≤s by linarith)
  have u := (rounded N i x).1
  rw [same] at u
  have t := (rounded N i z).2
  rw [p, add_mul] at u
  rw [q, add_mul] at t
  rw [add_mul] at g
  linarith only [h,g,u,t]

/-- Within each of the two affine branches, each parity class hits a
given integer cell at most once. -/
theorem four (N i y : ℕ) : PrimitiveRoots.tally (fun x => path N i x=y) N ≤ 4 := by
  let slope := fun j : ℕ => if j<2 then scale i else scale i/2
  apply FloorUnion.cover _ (fun j x => path N i x=y ∧ x%2=j%2 ∧
    point N i x=((N:ℝ)+x)*slope j)
  · intro x l h
    rcases branches i l with p|p
    · exact ⟨x%2,by omega,h,by omega,by unfold slope; rw [if_pos (by omega)]; exact p⟩
    · refine ⟨x%2+2,by omega,h,by omega,?_⟩
      simpa [slope] using p
  · rintro j _ x _ z _ ⟨b,c,p⟩ ⟨d,e,q⟩
    have u : 1≤scale i := by
      unfold scale
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg (Int.fract_nonneg _) logPos.le)
    have h : 1≤2*slope j := by unfold slope;split <;> linarith
    rcases lt_trichotomy x z with l|l|l
    · exact False.elim (apart h p q l (c.trans e.symm) (b.trans d.symm))
    · exact l
    · exact False.elim (apart h q p l (e.trans c.symm) (d.trans b.symm))

theorem thin (N i y : ℕ) : PrimitiveRoots.tally (fun x => path N i x=y) N ≤ 6 :=
  Nat.le_trans (four N i y) (by decide)

end TurnPath
