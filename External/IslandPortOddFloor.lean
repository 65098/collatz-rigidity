-- Lean 4.30.0-rc2. A linear lower bound on actual odd work beyond h/2.
import IslandPortMetric
namespace IslandPortOddFloor
set_option maxRecDepth 16384
open IslandRestart IslandLadder IslandLadderLog Clock24

theorem mono {x i j : ℕ} (l : i≤j) : odds x i≤odds x j := by
  induction j,l using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [odds];omega

theorem length {x d k t u : ℕ} (p : First d x t) (q : First (d+k) x u) :
    u≤t+k+1+2*(odds x u-odds x t) := by
  have m := mono (x:=x) (StripClock.first_le p q (by omega))
  have e : 3^(odds x u-odds x t)≤2^(2*(odds x u-odds x t)) := by
    rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have b := before q
  have w := p.1
  unfold Hit at w
  suffices 2^u ≤ 2^(t+k+1+2*(odds x u-odds x t)) from by
    by_contra! w;exact this.not_gt (Nat.pow_lt_pow_right (by decide : 1<2) w)
  calc
    2^u ≤ _ := b
    _ = 3^odds x t*2^d*2^k*2*3^(odds x u-odds x t) := by
      rw [pow_add 2 d,show 3^odds x u=3^odds x t*3^(odds x u-odds x t) by rw [← pow_add,Nat.add_sub_of_le m]]
      ring
    _ ≤ 2^t*2^k*2*2^(2*(odds x u-odds x t)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w)) e
    _ = _ := by rw [pow_add 2 (t+k+1),pow_succ 2 (t+k),pow_add 2 t]

theorem advanceMany {k h d x u : ℕ} (f : ¬Fail k h x) (a : First d x u)
    (b : u≤6*d) (n : ℕ) (g : d+n*k+6*k≤h) :
    ∃ v, First (d+n*k) x v ∧ v≤u+6*(n*k) ∧ 500*v+2400*n≥500*u+2310*(n*k) := by
  induction n with
  | zero => exact ⟨u,by simpa using a,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at g ⊢
    obtain ⟨v,r,l,o⟩ := ih (by omega)
    have m : GuardClockWall.Good (6*k) (CrossScale.run x v) :=
      fun e => f ⟨d+n*k,by omega,v,by omega,r,e⟩
    obtain ⟨w,q,j,z⟩ := advance r m
    rw [← add_assoc]
    exact ⟨w,q,by omega,by omega⟩

theorem cost {h x t : ℕ} (l : 2^128≤h) (g : ¬badAt h x) (p : First (h/8) x t) :
    h ≤ 50*(odds x t-odds x (h/2)) := by
  let k := step h
  have a : 32768≤k := by unfold k step;omega
  have z : 1000*k≤h := by
    have m : 128≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
    have q := (StripSpan.cubic _ m).trans (Nat.log2_self_le (by omega))
    have y := Nat.pow_le_pow_right (by omega : 0<h.log2+1) (by decide : 1≤3)
    rw [pow_one] at y
    change 1000*(32768*(h.log2+1))≤h
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by decide : 1000*32768≤2^40) y).trans q
  have cut (D : ℕ) : D/k*k≤D ∧ D<D/k*k+k := by
    have r := Nat.mod_add_div D k
    have v := Nat.mod_lt D (by omega : 0<k)
    rw [mul_comm k] at r
    omega
  let m := (h/9)/k
  let n := (h/8-h/9)/k
  have M : m*k≤h/9 ∧ h/9<m*k+k := cut _
  have N : n*k≤h/8-h/9 ∧ h/8-h/9<n*k+k := cut _
  have A : 32768*m≤m*k := by rw [mul_comm];exact Nat.mul_le_mul_left _ a
  have B : 32768*n≤n*k := by rw [mul_comm];exact Nat.mul_le_mul_left _ a
  change ¬Fail k h x at g
  obtain ⟨u,f,b,c⟩ := ladder g m (by omega)
  obtain ⟨v,r,_,e⟩ := advanceMany g f b n (by omega)
  have w := length f r
  have U := mono (x:=x) (by omega : h/2≤u)
  have V := mono (x:=x) (StripClock.first_le r p (by omega))
  omega
#print axioms cost
end IslandPortOddFloor
