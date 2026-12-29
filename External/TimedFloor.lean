import TimedSlice
namespace TimedFloor
open Finset Classical Filter Topology RapidWeights TimedClock StreamClock TimedPush TimedStock
noncomputable section

def d (n : ℕ) := 12*(n.log2+1)
def H (n : ℕ) := 2^(d n+1)-1
def lost (n B : ℕ) := (targets (H n)).filter (avoids B (n/800))

theorem height (n : ℕ) : n^12 ≤ H n ∧ H n ≤ 2^RapidCut.bottom n := by
  have a : n < 2^(n.log2+1) := Nat.lt_log2_self
  have f : n^12 ≤ 2^d n := by
    rw [d,mul_comm 12,pow_mul]
    exact Nat.pow_le_pow_left a.le _
  have g := RapidPath.big n
  have v : n.log2 ≤ RapidCut.scale n := by
    by_cases e : n=0
    · simp [e]
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.log2_self_le e).trans (show n ≤ 2^RapidCut.scale n by omega))
  have l : 2^(d n+1) ≤ 2^RapidCut.bottom n :=
    Nat.pow_le_pow_right (by decide) (by unfold d RapidCut.bottom;omega)
  unfold H
  rw [pow_succ 2 (d n)] at l ⊢
  have := Nat.two_pow_pos (d n)
  omega

theorem interval (n : ℕ) : targets (H n) = shell (d n) := by
  ext x
  simp only [targets,H,shell,mem_Icc,mem_Ico,pow_succ]
  have := Nat.two_pow_pos (d n)
  omega

theorem square (j : ℕ) (h : 4 ≤ j) : j*j ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ]
    nlinarith

theorem room (c : ℕ) : ∀ᶠ n in atTop, c*(n.log2+1) ≤ n := by
  filter_upwards [RapidLimit.grow.eventually (eventually_ge_atTop (4+2*c)),eventually_gt_atTop 0]
    with n h p
  have k := (square _ (by omega : 4 ≤ n.log2)).trans (Nat.log2_self_le p.ne')
  exact le_trans (Nat.mul_le_mul_left c (show n.log2+1 ≤ 2*n.log2 by omega))
    (by linarith only [Nat.mul_le_mul_right n.log2 (show 2*c ≤ n.log2 by omega),k])

theorem time (m R : ℕ) :
    ∀ᶠ n in atTop, 5000*m ≤ d n ∧ 20*m+budget (d n) m R ≤ n/800 := by
  filter_upwards [room (800*(20*m+R*12*(2000*m))),
    RapidLimit.grow.eventually (eventually_ge_atTop (5000*m))] with n w f
  unfold d budget
  refine ⟨by omega,?_⟩
  rw [Nat.le_div_iff_mul_le (by decide : 0<800)]
  linarith only [w,Nat.zero_le (m*n.log2)]

theorem sparse (c : ℕ) : ∃ b : ℕ, 0<b ∧ ∀ᶠ n in atTop, ∀ B ≥ b, c*(lost n B).card ≤ H n := by
  obtain ⟨m,R,_,_,u⟩ := TimedSlice.choose c
  refine ⟨2^(4*m),Nat.two_pow_pos _,?_⟩
  filter_upwards [time m R] with n h
  intro B v
  unfold lost
  rw [interval]
  have f := u _ _ _ h.1 h.2 v
  unfold StreamTransfer.starts at f
  unfold H
  rw [pow_succ]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ c)).trans (f.le.trans (by have := Nat.two_pow_pos (d n);omega))
#print axioms sparse
end
end TimedFloor
