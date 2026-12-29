-- Lean 4.30.0-rc2. Conditional survival after forgetting an exponential initial intercept.
import ActiveSurvival
import GuardRankNormal
namespace GuardWalkBurn
open ActiveWalk
noncomputable section

theorem square (s : S) : (level (L s))^2+(level (R s))^2≤2*((level s)^2+1) := by
  rcases s with ⟨_|k,c⟩
  · simp only [level,L,R,if_true];split <;> norm_num
  simp only [level,L,R,Nat.succ_ne_zero,if_false]
  split <;> simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] <;> ring_nf <;> linarith

theorem start (D : Budget) (H : ℕ) (p : 1≤H) (s : S) :
    H * tree live (H^2) s ≤ 29*height D s := by
  let g (a : S) := (H:ℝ)*Sharp.charge D H a
  have l (a : S) : 0≤g a := mul_nonneg (Nat.cast_nonneg _) (Sharp.fee D H a).1
  have d (a : S) : (H:ℝ)*live a ≤ g a-mean g a+height D a := by
    have u := mul_le_mul_of_nonneg_left (Sharp.fee D H a).2 (Nat.cast_nonneg (α:=ℝ) H)
    unfold mean at *
    unfold g height
    linarith [raw H a,D.free a]
  have w := trade (Nat.cast_nonneg _) l liveFalls (stable D) d (H^2) s
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have t : Sharp.cost H ≤ 28*(H:ℝ) := by
    have a := (Sharp.capCost H).2;unfold width at a;linarith
  have f : 0≤height D s := add_nonneg (Nat.cast_nonneg _) (D.free s)
  have j : D.V s + ↑(min s.1 H) ≤ height D s := by
    unfold height level
    rw [add_comm];exact add_le_add (Nat.cast_le.mpr (min_le_left _ _)) le_rfl
  have c := (Sharp.capCharge D H s).trans (mul_le_mul t j
    (add_nonneg (D.free _) (Nat.cast_nonneg _)) (by positivity))
  have z := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) H)
  unfold g at w
  rw [Nat.cast_pow] at w
  apply le_of_mul_le_mul_left _ (pow_pos (show 0<(H:ℝ) by linarith) 2)
  linarith only [w,z]

theorem burn (D : Budget) {H : ℕ} (p : 1≤H) {u : ℝ} (l : 0≤u) (n : ℕ) (s : S) :
    u*H*tree live (H^2+n) s ≤
      29*(u*((0.98:ℝ)^n*(psi s-100)+100+D.B) + (level s)^2+n+u^2) := by
  induction n generalizing s with
  | zero =>
    have a : live s≤1 := by unfold live;split <;> norm_num
    have c := (D.capOne s).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left a (by linarith [D.pos] : 0≤D.B)))
    have z := mul_le_mul_of_nonneg_left (start D H p s) l
    unfold height at z
    rw [Nat.cast_zero,pow_zero,Nat.add_zero]
    nlinarith only [z,mul_le_mul_of_nonneg_left c l,l,sq_nonneg (u-level s),sq_nonneg u,
      sq_nonneg (level s)]
  | succ n ih =>
    have q := ih (L s)
    have v := ih (R s)
    have t : psi (L s)+psi (R s) ≤ 1.96 * psi s + 4 := by
      have h := pow_le_one₀ rp.le (by norm_num [ActiveWalk.r] : ActiveWalk.r≤1) (n:=s.1)
      linarith only [drift s,h]
    have f := mul_le_mul_of_nonneg_left t (show 0≤u*(0.98:ℝ)^n by positivity)
    rw [← Nat.add_assoc,tree,mean,pow_succ (0.98:ℝ),Nat.cast_succ]
    -- Constant drift is absorbed by a geometric reserve.
    linarith only [q,v,f,square s]
#print axioms burn
end
end GuardWalkBurn
