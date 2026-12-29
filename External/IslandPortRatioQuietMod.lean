-- Lean 4.30.0-rc2. Requires GuardLinkQuietDen from session three.
-- No Rules, common clock box, or resolution assumptions.
import GuardLinkQuietDen
import IslandPortRatioQuietVector
namespace IslandPortRatioQuietMod
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkJumpBox
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind IslandPortRatioPalette
open GuardLinkQuietDen GuardLinkQuietGrid GuardLinkQuietActive StripTriStamp Finset Classical
open GuardLinkQuietSqueeze IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
theorem digit (p : real (F f a)) (g : RowsAt f x E (r x)) (h : RowsAt f y E (r y)) (M : a∈E)
    (i : Arm n) : (radix n:ℤ) ∣ V f r a i x - V f r a i y := by
  have H := congrArg Prod.snd ((info p (h.1 a M).1 i.1).2.trans (info p (g.1 a M).1 i.1).2.symm)
  have q : Nat.ModEq (radix n) (value (F f a) i.1 i.2 (r y a)) (value (F f a) i.1 i.2 (r x a)) := by
    rcases i with ⟨v,b⟩
    cases b
    · exact congrArg (fun v : Tag => v.2.2.1) H
    exact congrArg (fun v : Tag => v.2.2.2) H
  exact Nat.modEq_iff_dvd.mp q
theorem necessary (p : real (F f a)) (g : RowsAt f x E (r x)) (h : RowsAt f y E (r y)) (M : a∈E)
    (e : L f r a i j x=L f r a i j y) :
    (radix n:ℤ)*den (F f a) i j ∣ V f r a i x - V f r a i y := by
  have eq : den (F f a) i j*(V f r a j x-V f r a j y)=den (F f a) j i*(V f r a i x-V f r a i y) := by
    unfold L at e
    linear_combination e
  have R : 0<radix n := Nat.two_pow_pos _
  have b := ForestJumpDiv.two R (digit p g h M i) (digit p g h M j) eq
  have c := ForestJumpDiv.three R (digit p g h M i) (digit p g h M j) eq
  have z (v w : ℕ) : v-w-(w-v)=v-w := by omega
  rw [z] at b c
  unfold den
  rw [mul_comm ((3:ℤ)^_),←mul_assoc]
  exact ForestJumpDiv.combine R b c
theorem twice (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (X : x∈A∪B) (Y : y∈A∪B) (j : Arm n) :
    |L f r a i j x-L f r a i j y| < 2*den (F f a) i j := by
  have t (s) (S : s∈A) (t) (U : t∈B) :=
    abs_lt.mp (small p (g s (u S)) (g t (v U)) k M (every p g u v H S U h) j)
  obtain ⟨m,T,q,Q,_⟩ := h
  have pos := positive (F f a) i j
  rw [abs_lt]
  rcases mem_union.mp X with b|b <;> rcases mem_union.mp Y with c|c
  · have := t x b q Q;have := t y c q Q;omega
  · have := t x b y c;omega
  · have := t y c x b;omega
  have := t m T x b;have := t m T y c;omega
theorem iffMod (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i)
    (X : x∈A∪B) (Y : y∈A∪B) (j : Arm n) :
    L f r a i j x=L f r a i j y ↔
    (radix n:ℤ)*den (F f a) i j ∣ V f r a i x - V f r a i y := by
  have G := g x (union_subset u v X)
  have J := g y (union_subset u v Y)
  refine ⟨necessary (p a M) G J M,fun e => sub_eq_zero.mp ?_⟩
  apply IslandPortRatioQuietVector.flat (v:=(radix n:ℤ)*den (F f a) i j)
  · unfold L
    rw [sub_sub_sub_comm,←mul_sub,←mul_sub,mul_comm (radix n:ℤ)]
    rw [mul_comm (radix n:ℤ)] at e
    exact dvd_sub (mul_dvd_mul_left _ (digit (p a M) G J M j)) (dvd_mul_of_dvd_right e _)
  have z : 2≤radix n := by
    unfold radix
    exact (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (twice p g k M u v H h X Y j).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast z) (positive _ _ _).le)
#print axioms iffMod
end
end IslandPortRatioQuietMod
