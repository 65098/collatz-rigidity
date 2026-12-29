import NetGoal
namespace ScaleCount
open Finset Classical CrossScale NetCount TimedShift Filter Topology
noncomputable section
variable {P : ℕ → Prop} {n d t : ℕ}
def bit (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0
def ratio (P : ℕ → Prop) (n : ℕ) := num P n / n

theorem unit (P : ℕ → Prop) (n : ℕ) : ratio P n ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := rangeBound P n
  refine ⟨div_nonneg a (by positivity),?_⟩
  by_cases q : n=0
  · simp [ratio,q]
  exact (div_le_one (by positivity)).mpr b

theorem succ (P : ℕ → Prop) (n : ℕ) : num P (n+1) = num P n + bit P n := by
  have e (k) : num P k = ∑ i ∈ range k, bit P i := by
    unfold bit num
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [e,e,sum_range_succ]

theorem even (h : ∀ x, P (T x) ↔ P x) (n : ℕ) : bit P (2*n) = bit P n := by
  have e : P (2*n) ↔ P n := by simpa [T] using (h (2*n)).symm
  simp only [bit,e]

theorem odd (h : ∀ x, P (T x) ↔ P x) (n : ℕ) : bit P (3*n+2) = bit P (2*n+1) := by
  have e := h (2*n+1)
  rw [show T (2*n+1)=3*n+2 by unfold T;split <;> omega] at e
  simp only [bit,e]

def err (t x : ℕ) : ℝ := different t x (x+1)
def cost (t n : ℕ) := ∑ x ∈ range n, err t x

theorem changeBound (h : ∀ x, P (T x) ↔ P x) (t x : ℕ) :
    |bit P x-bit P (x+1)| ≤ err t x := by
  unfold err different
  split
  next e =>
    have v : P x ↔ P (x+1) := by rw [←NetShift.stable h x t,e,NetShift.stable h]
    simp [bit,v]
  unfold bit
  split <;> split <;> norm_num

theorem two (h : ∀ x, P (T x) ↔ P x) (t n : ℕ) :
    |num P (2*n) - 2*num P n| ≤ cost t (2*n) := by
  induction n with
  | zero => simp [num,cost]
  | succ n ih =>
    have g := abs_le.mp (changeBound h t (2*n))
    rw [even h] at g
    have c : 0 ≤ err t (2*n+1) := Nat.cast_nonneg _
    unfold cost at *
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,succ,succ,succ,even h,
      sum_range_succ,sum_range_succ]
    rw [abs_le] at ih ⊢
    constructor <;> linarith only [ih.1,ih.2,g.1,g.2,c]

theorem three (h : ∀ x, P (T x) ↔ P x) (t n : ℕ) :
    |num P (3*n)-3*num P n| ≤ 2*cost t (3*n)+3*cost t (2*n) := by
  induction n with
  | zero => simp [num,cost]
  | succ n ih =>
    have g := abs_le.mp (changeBound h t (2*n))
    rw [even h] at g
    have a := abs_le.mp (changeBound h t (3*n))
    have b := abs_le.mp (changeBound h t (3*n+1))
    rw [show 3*n+1+1=3*n+2 by omega,odd h] at b
    have c : 0 ≤ err t (3*n+2) := Nat.cast_nonneg _
    have d : 0 ≤ err t (2*n+1) := Nat.cast_nonneg _
    have e : 0 ≤ err t (3*n) := Nat.cast_nonneg _
    unfold cost at *
    rw [Nat.mul_succ,Nat.mul_succ,show 3*n+3=3*n+2+1 by omega,succ,odd h,
      show 3*n+2=3*n+1+1 by omega,succ,succ,succ,sum_range_succ,sum_range_succ,sum_range_succ,
      show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ]
    rw [abs_le] at ih ⊢
    constructor <;> linarith only [ih.1,ih.2,g.1,g.2,a.1,a.2,b.1,b.2,c,d,e]

theorem small (p : 2^t≤n) (v : d=2 ∨ d=3) :
    cost t (d*n) ≤ 12*n*FuseLimit.miss t (0,1) := by
  unfold cost err
  rw [←Nat.Ico_zero_eq_range]
  exact NetShift.mismatch p (by rcases v with rfl|rfl <;> omega)
#print axioms three
end
end ScaleCount
