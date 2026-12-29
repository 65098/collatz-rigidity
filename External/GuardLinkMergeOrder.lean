-- Lean 4.30.0-rc2. Lexicographic order at every prefix clock before the common landing.
import GuardLinkMergeShift
namespace GuardLinkMergeOrder
open FloorVisits Clock24 CrossScale GuardDualTable ForestGateFamily StripPoolAfter
variable {n x y z v m r B : ℕ}
theorem tail (p : Landing B x z m) (a : r≤m) :
    Landing B (run x r) z (m-r) := by
  refine ⟨by rw [←shifted,Nat.add_sub_of_le a,p.1],p.2.1,?_⟩
  intro i I
  rw [←shifted]
  exact p.2.2 _ (by omega)

theorem mono (a : 2^128≤n) (s : Strong n z v) (h : m≤M n)
    (p : Landing (2^height n) x z m) (q : Landing (2^height n) y v m)
    (e : odds x m=odds y m) (l : x≤y) : z<v := by
  have u := (GuardPackSpace.line p e).2
  have w := (GuardPackSpace.line q rfl).1
  have d : z≤v+odds y m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    linarith only [u,w,Nat.mul_le_mul_left (3^odds y m) l]
  by_contra! f
  have := (ForestGateFiber.oddCount y m).trans h
  obtain ⟨_,_,b,t,_⟩ := GuardLinkTopWindow.scales a
  have r : 0<M n := Nat.succ_pos _
  exact s.1 ⟨by omega,by omega⟩

theorem lex (a : 2^128≤n) (s : Strong n z v) (h : m≤M n) (b : 16*m≤2^height n)
    (p : Landing (2^height n) x z m) (q : Landing (2^height n) y v m)
    (e : odds x m=odds y m) (l : r<m) :
    (odds x r<odds y r → 5*run x r<4*run y r) ∧
    (run x r<run y r ↔ odds x r<odds y r ∨ odds x r=odds y r ∧ x<y) := by
  have P := tail p l.le
  have Q := tail q l.le
  have o := ChargeLanding.splitOdds x r (m-r)
  have u := ChargeLanding.splitOdds y r (m-r)
  rw [Nat.add_sub_of_le l.le] at o u
  have f : odds x r<odds y r → 5*run x r<4*run y r := by
    intro t
    by_contra! w
    have := GuardLinkFlowClock.one Q P (by omega) (by omega) w
    omega
  refine ⟨f,?_⟩
  constructor
  · intro t
    have := GuardLinkFlowClock.one P Q (by omega) (by omega) (by omega)
    by_cases j : odds x r=odds y r
    · right
      refine ⟨j,?_⟩
      by_contra! c
      exact (mono a s (by omega) P Q (by omega) t.le).not_ge
        (mono a (StripPoolAfter.symm s) h q p e.symm c).le
    left;omega
  rintro (t|⟨t,i⟩)
  · have := f t;omega
  by_contra! c
  exact (mono a s h p q e i.le).not_ge
    (mono a (StripPoolAfter.symm s) (by omega) Q P (by omega) c).le
#print axioms lex
end GuardLinkMergeOrder
