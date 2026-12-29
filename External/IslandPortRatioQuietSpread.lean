-- Lean 4.30.0-rc2. A single active arm eliminates the second weight from the diameter.
import IslandPortRatioQuietThreshold
namespace IslandPortRatioQuietSpread
open IslandPortRatioPalette ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical GuardLinkJumpSafe GuardLinkJump GuardLinkJumpChain
noncomputable section
variable {n O T w : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
theorem one {s t : Slot} {u v z : ℤ} (rel : ratio s t u v) (U : 0<u)
    (D : 0<v) (h : ¬s.A*z<s.M*s.Y) (g : t.A*z<t.M*(t.Y+1)) :
    -(v:ℤ)<v*t.Y-u*s.Y := by
  unfold ratio at rel
  apply lt_of_mul_lt_mul_left _ (mul_pos s.hm t.hm).le
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) (mul_pos U t.hm).le,
    mul_lt_mul_of_pos_left g (mul_pos D s.hm),congrArg (fun q => q*z) rel]
theorem band (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (M : a∈E) (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (X : x∈W) (Y : y∈W) (h : active f r E i x y) :
    let L := potential f r a O T w i j
    |L x-L y| < weight (F f a) O T w i := by
  intro L
  let S := fun m (z : Arm n) => slot (F f m) (r x m) (r y m) z.1 z.2
  have eq (m) (N : m∈E) (z : Arm n) : S m z=S a z :=
    pinned (k m N a M) ((g x X).2 m N a M z.1 z.2) ((g y Y).2 m N a M z.1 z.2)
  let u := weight (F f a) O T w j
  let v := weight (F f a) O T w i
  have U : 0<u := (factor c (r x a) (r y a)).1
  have D : 0<v := (factor b (r x a) (r y a)).1
  have rel : ratio (S a i) (S a j) u v := same b c _ _
  have gap : L x-L y=v*(S a j).Y-u*(S a i).Y := by
    change L x-L y=v*(V f r a j x-V f r a j y)-u*(V f r a i x-V f r a i y)
    unfold L potential v u
    ring
  have sig (m) (N : m∈E) :
      less f r m i x y ↔ (S a i).A*gapAt f r x y m < (S a i).M*(S a i).Y := by
    rw [←eq m N]
    exact sign (i:=i) (p m N) N (g x X) (g y Y)
  have bounds (m) (N : m∈E) :
      (S a j).M*((S a j).Y-1)<(S a j).A*gapAt f r x y m ∧
      (S a j).A*gapAt f r x y m<(S a j).M*((S a j).Y+1) := by
    rw [←eq m N]
    let P := F f m
    have F := identity (p m N) ((g x X).1 m N).1 ((g y Y).1 m N).1 j.1 j.2
    have u : rem0 P j.1 j.2 (r x m)<GuardLinkPoolPhase.m P j.1 j.2 := Nat.mod_lt _ (pos ..)
    have w : rem0 P j.1 j.2 (r y m)<GuardLinkPoolPhase.m P j.1 j.2 := Nat.mod_lt _ (pos ..)
    dsimp [S,slot,gapAt,diff,P,disp] at F u w ⊢
    constructor <;> linarith
  obtain ⟨q,Q,t,H,B⟩ := h
  have ne : ¬(less f r q i x y ↔ less f r t i x y) :=
    fun z => (ForestQuietTransfer.iffOrder p (g x X) (g y Y) Q H i.1 i.2).mpr z B
  have lo (m) (N : m∈E) (z : ¬less f r m i x y) :=
    one rel U D (mt (sig m N).mpr z) (bounds m N).2
  have hi (m) (N : m∈E) (z : less f r m i x y) :
      v*(S a j).Y-u*(S a i).Y<v := by
    unfold ratio at rel
    apply lt_of_mul_lt_mul_left _ (mul_pos (S a i).hm (S a j).hm).le
    linarith only [mul_lt_mul_of_pos_left ((sig m N).mp z) (mul_pos U (S a j).hm),
      mul_lt_mul_of_pos_left (bounds m N).1 (mul_pos D (S a i).hm),
      congrArg (fun q => q*gapAt f r x y m) rel]
  rw [gap,abs_lt]
  by_cases z : less f r q i x y
  · exact ⟨lo t H (fun e => ne (iff_of_true z e)),hi q Q z⟩
  exact ⟨lo q Q z,hi t H (by by_contra w;exact ne (iff_of_false z w))⟩
#print axioms band
end
end IslandPortRatioQuietSpread
