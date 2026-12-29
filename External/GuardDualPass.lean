-- Lean 4.30.0-rc2. Read actual transit distances at every common intermediate gate.
import GuardDualControl
import ForestLateJoint
namespace GuardDualPass
open GuardDualTable GuardDualFuture GuardDualLate GuardDualCross ForestGateFamily
open GateTest Finset Classical Filter FloorVisits IslandPortGateDest ForestLateScale
open ForestDualGate ForestBucketGrid
noncomputable section
variable {n : ℕ}
theorem passage {F : Data n} {P L : ℕ} (g : Far P L F)
    {j k : Fin (n+1)} (h : F.h k+9≤F.h j)
    {B x y t u : ℕ} (l : Landing B (F.z j) x t) (r : Landing B (F.v k) y u)
    (a : 0<t) (b : 0<u) (e : t≤L) (f : u≤L) (c : P*max t u≤B) :
    B<2*P*(x-y) ∨ B<2*P*(y-x) := by
  have s : ¬Close P x y := by
    intro z
    apply g j k h
    refine ⟨t,e,u,f,fun i v => ?_,fun i v => ?_,?_⟩
    · exact (Nat.mul_le_mul_left _ (le_max_left ..)).trans (c.trans (l.2.2 i v).le)
    · exact (Nat.mul_le_mul_left _ (le_max_right ..)).trans (c.trans (r.2.2 i v).le)
    rw [l.1,r.1];exact z
  have p := highSide l a
  have q := highSide r b
  unfold Close at s
  by_cases z : P*y≤(P+1)*x
  · have w : (P+1)*y<P*x := lt_of_not_ge (fun m => s ⟨m,z⟩)
    left
    linarith only [w,q,Nat.mul_le_mul_left P (show x≤x-y+y by omega)]
  right
  linarith only [lt_of_not_ge z,p,Nat.mul_le_mul_left P (show y≤y-x+x by omega)]

def Test (F : Data n) := ∀ j k,F.h k+9≤F.h j →
  ∀ t≤last n,∀ B x y m u, Landing B (F.z j) x m → Landing B (F.v k) y u →
  0<m → 0<u → m≤2^t → u≤2^t → 2^(cut n t)*max m u≤B →
    Converges x ∧ ¬Converges y ∧
    (B<2^(cut n t+1)*(x-y) ∨ B<2^(cut n t+1)*(y-x))
theorem test {F : Data n} (d : Ok F) (f : ForestLateJoint.All F) : Test F := by
  intro j k h t v B x y m u l r a b e g p
  have c := ((d.2 j).2.2.2.2.2.2).1
  have q := ((d.2 k).2.2.2.2.2.2).2
  refine ⟨by rw [← l.1];exact (WordCover.reach _ _).mp c,
    by rw [← r.1];exact fun z => q ((WordCover.reach _ _).mpr z),?_⟩
  rw [pow_succ']
  exact passage (f t v) h l r a b e g p
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Uniform S D ∧
      (∀ i∈S, ForestLateJoint.All (D i) ∧ Test (D i)) ∧
      2^bits n < (S.card+1)*2^(ForestBucketBudget.charge n+1) := by
  apply (ForestLateJoint.forced bad).mono
  rintro n ⟨S,D,g,h,p⟩
  exact ⟨S,D,g,fun i v => ⟨h i v,test (g.1.1.1.1 i v) (h i v)⟩,p⟩
#print axioms forced
end
end GuardDualPass
