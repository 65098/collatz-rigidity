import FuseChain
import IslandPortRatioFutureDrop
import Proofs.CentralSupport
namespace GridRate
open Finset Classical CrossScale GateTest FuseCount FuseWarm FuseTime
noncomputable section
variable {T H R h c N : ℕ} {X : ℕ → ℕ}

def diff (x y : ℕ) : ℕ := if Converges x ↔ Converges y then 0 else 1

theorem segment (l : line X) (t h c : ℕ) :
    (↑(∑ i ∈ range (2^t), diff (X i) (3^h*X i+c)):ℝ) ≤
      2^t*FuseLimit.miss t (h,c) := by
  have r : line (fun i => 3^h*X i+c) := by
    obtain ⟨x,d,u,e⟩ := l
    refine ⟨3^h*x+c,3^h*d,?_,fun i => ?_⟩
    · rw [Nat.mul_mod,Nat.pow_mod,u];simp
    · dsimp only;rw [e];ring
  rw [Nat.cast_sum]
  apply le_trans _ (count t (h,c) X _ l r (by intro i;simp [FuseStep.link]))
  apply sum_le_sum
  intro i _
  unfold fail diff
  by_cases e : run (X i) t = run (3^h*X i+c) t
  · rw [if_pos e]
    have g : Converges (X i) ↔ Converges (3^h*X i+c) := by
      change (∃ j, run (X i) j=1) ↔ ∃ j, run (3^h*X i+c) j=1
      rw [WordCover.reach (X i) t,WordCover.reach (3^h*X i+c) t,e]
    rw [if_pos g];simp
  · rw [if_neg e];split <;> norm_num

theorem uniform (l : line X) (u : Ready T) (p : 0 < H) (i : h ≤ R) (b : c ≤ 2^(R*R))
    (a : 2^(clock H R) ≤ N) :
    (H:ℝ)*↑(∑ j ∈ range N, diff (X j) (3^h*X j+c)) ≤ 2*N*price T R := by
  let t := clock H R
  let f := fun j => diff (X j) (3^h*X j+c)
  have block (m : ℕ) :
      (↑(∑ j ∈ range (m*2^t), f j):ℝ) ≤ (m:ℝ)*2^t*FuseLimit.miss t (h,c) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,sum_range_add,Nat.cast_add,Nat.cast_succ,add_mul,add_mul,one_mul]
      apply add_le_add ih
      apply segment (X:=fun j => X (m*2^t+j))
      obtain ⟨x,d,e,g⟩ := l
      exact ⟨x+d*(m*2^t),d,e,fun j => by dsimp only;rw [g];ring⟩
  let m := N/2^t+1
  have lo : N ≤ m*2^t := by
    unfold m
    rw [Nat.succ_mul]
    have e := Nat.mod_add_div N (2^t)
    have y := Nat.mod_lt N (Nat.two_pow_pos t)
    rw [mul_comm (2^t)] at e
    omega
  have hi : m*2^t ≤ 2*N := by
    unfold m
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) a
  have e : (m:ℝ)*2^t ≤ 2*N := by exact_mod_cast hi
  have z := sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono lo) (by intros;omega)
  apply (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr z).trans (block m))
    (Nat.cast_nonneg (α:=ℝ) H)).trans
  rw [mul_left_comm]
  exact mul_le_mul e (wide u p i b) (mul_nonneg (Nat.cast_nonneg _) (FuseLimit.pos _ _)) (by positivity)
#print axioms uniform
end
end GridRate
