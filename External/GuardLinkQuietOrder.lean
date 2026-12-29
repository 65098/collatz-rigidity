-- Lean 4.30.0-rc2. One signed comparison is inherited by every table.
import GuardLinkJumpLimit
import ForestQuietForced
namespace GuardLinkQuietOrder
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain
noncomputable section
variable {n d N : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a m : ℕ} {i j : Arm n}
def less (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (m : ℕ) (i : Arm n) (x y : ℕ) :=
  rem0 (F f m) i.1 i.2 (r x m)<rem0 (F f m) i.1 i.2 (r y m)
theorem sign (p : real (F f m)) (M : m∈E) (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y)) :
    let S := slot (F f m) (r x m) (r y m) i.1 i.2
    less f r m i x y ↔ S.A * diff (F f m) (r x m) (r y m) < S.M*S.Y := by
  have e := GuardLinkPoolPhase.identity p (X.1 m M).1 (Y.1 m M).1 i.1 i.2
  unfold disp at e
  simp only [less,slot,diff,e]
  omega
theorem lock {s t : Slot} {u v : ℤ} (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (e : v*t.Y=u*s.Y) (z : ℤ) :
    (s.A*z<s.M*s.Y ↔ t.A*z<t.M*t.Y) := by
  have aux {s t : Slot} {u v : ℤ} (r : ratio s t u v) (a : 0<u) (b : 0<v)
      (e : v*t.Y=u*s.Y) (h : s.A*z<s.M*s.Y) : t.A*z<t.M*t.Y := by
    apply lt_of_mul_lt_mul_left _ (mul_pos b s.hm).le
    unfold ratio at r
    linarith only [mul_lt_mul_of_pos_left h (mul_pos a t.hm),congrArg (fun k => k*z) r,
      congrArg (fun k => k*s.M*t.M) e]
  exact ⟨aux r a b e,aux (show ratio t s v u from Eq.symm r) b a e.symm⟩

theorem linked (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (M : m∈E) (p : real (F f m))
    (X : x∈W) (Y : y∈W) (e : Linked f r E W a d N i j x y) :
    less f r m i x y ↔ less f r m j x y := by
  let S := fun m (v : Arm n) => slot (F f m) (r x m) (r y m) v.1 v.2
  have eq (v : Arm n) : S m v=S a v :=
    pinned (k m M a A) ((g x X).2 m M a A v.1 v.2) ((g y Y).2 m M a A v.1 v.2)
  let P := F f a
  let H := N+oddN P i+oddN P j
  have box (v : Arm n) (l : oddN P v≤H) (t : timeN P v≤N) : Box P 0 0 H v :=
    ⟨by omega,by omega,by omega,by unfold H;omega⟩
  have b := box i (by unfold H;omega) (times e).1
  have c := box j (by unfold H;omega) (times e).2
  have L : weight P 0 0 H i*(S a j).Y=weight P 0 0 H j*(S a i).Y := by
    have t0 : 0+N≤H := by unfold H;omega
    have exp (v : Arm n) (t : timeN P v≤N) :
        weight P 0 0 H v = (2:ℤ)^(H-N)*weight P 0 0 N v := by
      unfold weight
      simp only [zero_add,show H-timeN P v=H-N+(N-timeN P v) by omega,pow_add]
      ring
    rw [exp i (times e).1,exp j (times e).2,mul_assoc,mul_assoc]
    exact congrArg (fun k => (2:ℤ)^(H-N)*k) (globalRatio g k R A e)
  refine Iff.trans (sign (i:=i) p M (g x X) (g y Y)) (Iff.trans ?_ (sign (i:=j) p M (g x X) (g y Y)).symm)
  change ((S m i).A*diff (F f m) (r x m) (r y m) <(S m i).M*(S m i).Y ↔ (S m j).A*diff (F f m) (r x m) (r y m) <(S m j).M*(S m j).Y)
  rw [eq i,eq j]
  exact lock (same b c _ _) (factor c 0 0).1 (factor b 0 0).1 L _
#print axioms linked
end
end GuardLinkQuietOrder
