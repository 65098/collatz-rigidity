import MinRadius
namespace MinDrift
open Finset Classical CrossScale Clock24 GuardClockTail FloorVisits TimedClock TimedFloor
open MinArrival MinRadius LoadPath
noncomputable section
variable {M x i j z : ℕ}

def D := 2*Real.log 2 - Real.log 3
def offset (x i : ℕ) := Real.log x + odds x i*Real.log 3 - i*Real.log 2
def close (x j : ℕ) :=
  |D*j-2*Real.log x| ≤ 50000*radius x ∧
  |D*odds x j-Real.log x| ≤ 25000*radius x ∧
  |D*((j+odds x j:ℕ):ℝ)-3*Real.log x| ≤ 75000*radius x

theorem driftPos : 0<D := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<2^2)
  rw [Real.log_pow] at h
  unfold D;push_cast at h;linarith

theorem dlog : D = Real.log (4/3) := by
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.log_pow,D]
  norm_num

theorem lower (p : 0<x) (w : 2^i ≤ 3^odds x i*x) : 0 ≤ offset x i := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<2^i)
    (show (2:ℝ)^i ≤ 3^odds x i*x by exact_mod_cast w)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  unfold offset;linarith

theorem upper {b : ℕ} (p : 0<x) (h : z ≤ 2^b) {Y : ℕ} (g : Landing Y x z i) :
    offset x i ≤ b := by
  have w := (LoadPath.lower g).trans (Nat.mul_le_mul_left (2^i) h)
  have y := Real.log_le_log (by positivity : (0:ℝ)<3^odds x i*x)
    (show (3:ℝ)^odds x i*x ≤ 2^i*2^b by exact_mod_cast w)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at y
  have f := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  unfold offset
  linarith only [y,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) b)]

theorem estimates (w : LoadFiber.Window M (H (bits M)))
    (v : z ∈ RapidWeights.targets (H (bits M))) (a : x ∈ LoadFiber.band M (H (bits M)) z i) :
    |dev x i| ≤ drift (bits M) ∧ 0 ≤ offset x i ∧ offset x i ≤ d (bits M)+1 := by
  obtain ⟨r,b⟩ := LoadFiber.line w a
  have p := w.pos.trans_le (mem_Ico.mp (mem_filter.mp a).1).1
  have f := LoadFiber.floorBound w v
  have q : toll (bits M)+1 ≤ z := by unfold toll at *;omega
  have y : 2^i ≤ 3^odds x i*x := by
    linarith only [b,Nat.mul_le_mul_left (2^i) q]
  have h : z ≤ 2^(d (bits M)+1) := (mem_Icc.mp v).2.trans (Nat.sub_le _ _)
  refine ⟨r,lower p y,?_⟩
  simpa using upper p h (mem_filter.mp a).2.2

theorem extend {R A B : ℝ}
    (a : |dev x i| ≤ A) (b : 0 ≤ offset x i) (c : offset x i ≤ B)
    (u : i ≤ j) (y : (j:ℝ) ≤ i+R) (e : A+B+R ≤ 20001*radius x) : close x j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  have h : (odds x (i+k):ℝ) ≤ odds x i+(k:ℝ) ∧ (odds x i:ℝ) ≤ odds x (i+k) := by
    exact_mod_cast (show odds x (i+k) ≤ odds x i+k ∧ odds x i ≤ odds x (i+k) by
      rw [ChargeLanding.splitOdds]
      have := Competition.oddsBound (run x i) k
      omega)
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have z2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have z3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have m : 0 ≤ A := (abs_nonneg _).trans a
  have r : 0 ≤ radius x := Real.sqrt_nonneg _
  have hD : D ≤ 1 := by rw [dlog];linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]
  have r0 : 0 ≤ R := by push_cast at y;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have n := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ R by push_cast at y;linarith) driftPos.le
  have f := mul_le_mul_of_nonneg_right hD r0
  have o1 := mul_le_mul_of_nonneg_left h.1 driftPos.le
  have o2 := mul_le_mul_of_nonneg_left h.2 driftPos.le
  have devBound {L U : ℝ} (p : 0≤L) (v : L ≤ U) : -A*U ≤ dev x i*L ∧ dev x i*L ≤ A*U := by
    obtain ⟨q1,q2⟩ := abs_le.mp a
    constructor <;> linarith only [mul_le_mul_of_nonneg_left v m,
      mul_le_mul_of_nonneg_right q1 p,mul_le_mul_of_nonneg_right q2 p]
  have l := devBound l2 (show Real.log 2 ≤ 1 by linarith)
  have t := devBound l3 (show Real.log 3 ≤ 2 by linarith)
  have g : D*i-2*Real.log x = dev x i*Real.log 3-2*offset x i := by unfold D dev offset;ring
  have v : D*odds x i-Real.log x = dev x i*Real.log 2-offset x i := by unfold D dev offset;ring
  have s : 0 ≤ D*k := mul_nonneg driftPos.le (Nat.cast_nonneg k)
  have i1 : |D*((i+k:ℕ):ℝ)-2*Real.log x| ≤ 50000*radius x := by
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [t.1,t.2,g,s,e,n,f,m,b,c,r0,r]
  have i2 : |D*odds x (i+k)-Real.log x| ≤ 25000*radius x := by
    apply abs_le.mpr
    constructor <;> linarith only [l.1,l.2,v,e,n,f,o1,o2,m,b,c,r0,r]
  refine ⟨i1,i2,abs_le.mpr ?_⟩
  rw [Nat.cast_add]
  constructor <;> linarith only [(abs_le.mp i1).1,(abs_le.mp i1).2,(abs_le.mp i2).1,(abs_le.mp i2).2]
#print axioms extend
end
end MinDrift
