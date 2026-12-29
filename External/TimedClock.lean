import TimedShell
import GuardClockWindow
namespace TimedClock
open CrossScale Clock24 GridVisit TimedDensity
noncomputable section

theorem track (x t : ℕ) : ∃ i, (TriplePath.C^[t] x = run x i ∧ i+odds x i=t) ∨
    (TriplePath.C^[t] x = 2*run x i ∧ i+odds x i=t+1) := by
  induction t with
  | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
  | succ t ih =>
    obtain ⟨i,⟨e,p⟩|⟨e,p⟩⟩ := ih
    · refine ⟨i+1,?_⟩
      rw [Function.iterate_succ_apply',e,run,odds]
      unfold TriplePath.C T
      split <;> omega
    · exact ⟨i,Or.inl ⟨by rw [Function.iterate_succ_apply',e];simp [TriplePath.C],p⟩⟩

def bits (M : ℕ) := M.log2+2
def limit (M : ℕ) := 97*bits M/20

theorem ordinary {M x : ℕ} (h : x ∈ fast) (b : x<2*M) :
    ∃ i, run x i=1 ∧ 1000*(i+odds x i) ≤ 7251*bits M := by
  obtain ⟨p,t,l,e⟩ := h
  have q : x ≤ 2^(bits M) := by
    have k : M < 2^(M.log2+1) := Nat.lt_log2_self
    unfold bits
    rw [show M.log2+2=M.log2+1+1 by omega,pow_succ]
    omega
  have g : (x:ℝ) ≤ 2^(bits M) := by exact_mod_cast q
  have w := Real.log_le_log (by positivity : (0:ℝ)<x) g
  rw [Real.log_pow] at w
  have f : 1000*(t:ℝ) ≤ 7251*bits M := by
    linarith only [w,l,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (bits M)),Nat.cast_nonneg (α:=ℝ) (bits M)]
  have eq : Erdos1135.collatzStep = TriplePath.C := funext CollatzDensity.ordinaryStep
  rw [eq] at e
  obtain ⟨i,⟨a,c⟩|⟨a,c⟩⟩ := track x t
  · refine ⟨i,by omega,?_⟩
    rw [c]
    exact_mod_cast f
  · omega

theorem compressed {M x : ℕ} (h : x ∈ fast) (b : x<2*M) : visits 32 (limit M) x := by
  obtain ⟨i,e,g⟩ := ordinary h b
  obtain ⟨j,a,l⟩ := FloorUnion.least (P:=fun j => run x j < 32) ⟨i,by omega⟩
  have z := l i (by omega)
  have p : 0<run x j := by
    have pos : ∀ t, 0<run x t := by
      intro t
      induction t with
      | zero => exact h.1
      | succ t ih => rw [run];unfold T;split <;> omega
    exact pos j
  refine ⟨j,?_,p,a⟩
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    have q : x ≤ 2^(M.log2+1+1) := by
      have k : M < 2^(M.log2+1) := Nat.lt_log2_self
      rw [pow_succ]
      omega
    have lower := GuardClockWindow.lower q j (by
      intro k hk
      by_contra! v
      have := l k v
      omega)
    have o : odds x j ≤ odds x i := by
      have m : Monotone (odds x) := monotone_nat_of_le_succ fun t => by
        rw [odds];omega
      exact m (by omega)
    unfold limit bits at *
    omega

theorem safe : checked 32 := GuardArmDrift.small
#print axioms compressed
end
end TimedClock
