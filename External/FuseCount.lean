import FuseStep
namespace FuseCount
open Finset Classical CrossScale FuseState FuseStep FuseLimit
noncomputable section

def line (X : ℕ → ℕ) := ∃ x d : ℕ, d%2=1 ∧ ∀ i, X i=x+d*i
def branch (X : ℕ → ℕ) (j i : ℕ) := T (X (2*i+j))

theorem bit {X : ℕ → ℕ} (l : line X) (j i : ℕ) : X (2*i+j)%2 = X j%2 := by
  obtain ⟨x,d,u,f⟩ := l
  rw [f,f,mul_add,mul_left_comm d 2]
  omega

theorem pair {X : ℕ → ℕ} (l : line X) :
    X 0%2=0 ∧ X 1%2=1 ∨ X 0%2=1 ∧ X 1%2=0 := by
  obtain ⟨x,d,u,f⟩ := l
  rw [f,f,mul_zero,mul_one]
  omega

theorem child {X : ℕ → ℕ} (l : line X) (j : ℕ) : line (branch X j) := by
  have g := bit l j
  obtain ⟨x,d,u,f⟩ := l
  by_cases a : X j%2=0
  · refine ⟨X j/2,d,u,?_⟩
    intro i
    rw [branch,T,if_pos ((g i).trans a),f,f,mul_add,mul_left_comm d 2]
    omega
  refine ⟨(3*X j+1)/2,3*d,by omega,?_⟩
  intro i
  rw [branch,T,if_neg (fun h => a ((g i).symm.trans h)),f,f,mul_add d,mul_left_comm d 2,
    mul_assoc 3 d i]
  omega

def fail (t x y : ℕ) : ℝ := if run x t = run y t then 0 else 1

theorem steps (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*2), f i =
    (∑ i ∈ range n, f (2*i+0)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,sum_range_succ _ (n*2),ih,sum_range_succ,
      sum_range_succ,mul_comm n 2,Nat.add_zero (2*n)]
    ring

theorem count (t : ℕ) (w : State) (X Y : ℕ → ℕ) (l : line X) (r : line Y)
    (u : ∀ i, link w (X i) (Y i)) :
    ∑ i ∈ range (2^t), fail t (X i) (Y i) ≤ 2^t*miss t w := by
  induction t generalizing w X Y with
  | zero =>
    rw [pow_zero,sum_range_one,pow_zero,one_mul,miss]
    split
    · rename_i a
      subst w
      have e := u 0
      simp [link] at e
      simp [fail,run,e]
    unfold fail
    split <;> norm_num
  | succ t ih =>
    have h (j : ℕ) :
        ∑ i ∈ range (2^t), fail (t+1) (X (2*i+j)) (Y (2*i+j)) ≤
          2^t*miss t (out w (X j%2)) := by
      have a (i : ℕ) := update w _ _ (u (2*i+j))
      simp_rw [bit l j] at a
      by_cases v : FuseStep.swap w (X j%2)
      · simp only [v,if_true] at a
        apply le_trans _ (ih _ (branch Y j) (branch X j) (child r j) (child l j) a)
        apply sum_le_sum
        intro i _
        unfold fail branch
        rw [add_comm t 1,Clock24.shifted,Clock24.shifted]
        change (if run (T _) t = run (T _) t then (0:ℝ) else 1) ≤ _
        simp only [run.eq_1]; split <;> split <;> first | exact le_rfl | omega
      simp only [v,if_false] at a
      apply le_trans _ (ih _ (branch X j) (branch Y j) (child l j) (child r j) a)
      apply sum_le_sum
      intro i _
      unfold fail branch
      rw [add_comm t 1,Clock24.shifted,Clock24.shifted]
      exact le_rfl
    rw [pow_succ,steps,pow_succ,miss]
    apply (add_le_add (h 0) (h 1)).trans
    rcases pair l with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> norm_num [out] <;> linarith

theorem adjacent (t x : ℕ) :
    ∑ i ∈ range (2^t), fail t (x+i) (x+i+1) ≤ 2^t*miss t (0,1) := by
  apply count t (0,1) (fun i => x+i) (fun i => x+i+1)
  · exact ⟨x,1,rfl,by simp⟩
  · exact ⟨x+1,1,rfl,fun _ => by dsimp;omega⟩
  intro i
  simp [link]

/-- The shift and affine exponent are fixed in the limit. -/
theorem affine (t x h c : ℕ) :
    ∑ i ∈ range (2^t), fail t (x+i) (3^h*(x+i)+c) ≤ 2^t*miss t (h,c) := by
  apply count t (h,c) (fun i => x+i) (fun i => 3^h*(x+i)+c)
  · exact ⟨x,1,rfl,by simp⟩
  · exact ⟨3^h*x+c,3^h,by rw [Nat.pow_mod];simp,fun _ => by ring⟩
  intro i
  simp [link]

#print axioms affine
end
end FuseCount
