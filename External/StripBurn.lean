-- Lean 4.30.0-rc2. Extends ActiveWalk.survival to any relative state after a fixed prefix.
import StripQuartic
namespace StripBurn
open ActiveWalk
noncomputable section

theorem any (D : Budget) (x : S) (H : ℕ) (p : 1≤H) :
    H * tree live (H^2) x ≤ 29*height D x := by
  let g (s) := (H:ℝ)*Sharp.charge D H s
  have l (s) : 0≤g s := mul_nonneg (Nat.cast_nonneg _) (Sharp.fee D H s).1
  have d (s) : (H:ℝ)*live s ≤ g s-mean g s+height D s := by
    have u := mul_le_mul_of_nonneg_left (Sharp.fee D H s).2 (Nat.cast_nonneg (α:=ℝ) H)
    unfold mean at *
    unfold g height
    linarith [raw H s,D.free s]
  have w := trade (Nat.cast_nonneg _) l liveFalls (stable D) d (H^2) x
  have c := Sharp.capCharge D H x
  have o : ((min x.1 H:ℕ):ℝ)≤level x := by unfold level;exact_mod_cast min_le_left x.1 H
  have h : 0≤height D x := add_nonneg (Nat.cast_nonneg _) (D.free _)
  have b : Sharp.charge D H x ≤ Sharp.cost H*height D x :=
    c.trans (mul_le_mul_of_nonneg_left (by unfold height;linarith) (Sharp.capCost H).1)
  have e : 1≤(H:ℝ) := by exact_mod_cast p
  have k : Sharp.cost H ≤ 28*(H:ℝ) := by
    have t := (Sharp.capCost H).2;unfold width at t;linarith
  have m := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right k h))
    (Nat.cast_nonneg (α:=ℝ) H)
  rw [Nat.cast_pow] at w
  unfold g at w
  apply le_of_mul_le_mul_left _ (pow_pos (show 0<(H:ℝ) by linarith) 2)
  linarith only [m,w]

theorem second (s : S) : (level (L s))^2+(level (ActiveWalk.R s))^2≤2*((level s)^2+1) := by
  rcases s with ⟨_|j,c⟩
  · simp only [level,L,R]
    split <;> norm_num
  simp only [level,L,R,Nat.succ_ne_zero,if_false]
  split <;> simp <;> ring_nf <;> linarith

theorem warm (D : Budget) (n : ℕ) (s : S) {R : ℝ} (r : 0<R) :
    tree (height D) n s ≤ ((level s)^2+n+R^2)/(2*R) +
      (49/50:ℝ)^n*psi s+100*(1-(49/50:ℝ)^n)+D.B := by
  induction n generalizing s with
  | zero =>
    have o : live s≤1 := by unfold live;split <;> norm_num
    have e := mul_le_mul_of_nonneg_left o (by linarith [D.pos] : 0≤D.B)
    have b : level s ≤ ((level s)^2+(0:ℕ)+R^2)/(2*R) := by
      rw [le_div_iff₀ (by positivity)];push_cast;nlinarith [sq_nonneg (level s-R)]
    rw [tree,pow_zero,one_mul]
    unfold height
    linarith [D.capOne s]
  | succ n ih =>
    have u := payDrift s
    have o : live s≤1 := by unfold live;split <;> norm_num
    unfold mean at u
    have v := mul_le_mul_of_nonneg_left
      (show psi (L s)+psi (ActiveWalk.R s) ≤ 2*((49/50:ℝ)*psi s+2) by linarith)
      (by positivity : 0≤(49/50:ℝ)^n)
    have k := pow_le_one₀ (by norm_num : (0:ℝ)≤49/50) (by norm_num : (49/50:ℝ)≤1) (n:=n)
    have b : ((level (L s))^2+n+R^2)/(2*R)+((level (ActiveWalk.R s))^2+n+R^2)/(2*R) ≤
        2*(((level s)^2+((n+1:ℕ):ℝ)+R^2)/(2*R)) := by
      rw [← add_div,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast;linarith [second s]
    rw [tree,mean,pow_succ (49/50:ℝ) n]
    linarith only [ih (L s),ih (ActiveWalk.R s),b,v,k]

theorem delayed (D : Budget) (n H : ℕ) (p : 1≤H) (s : S) :
    H*tree live (n+H^2) s≤29*tree (height D) n s := by
  induction n generalizing s with
  | zero => simpa [tree] using any D s H p
  | succ n ih =>
    rw [Nat.succ_add,tree,tree,mean,mean]
    linarith only [ih (L s),ih (ActiveWalk.R s)]

#print axioms any
#print axioms warm
#print axioms delayed
end
end StripBurn
