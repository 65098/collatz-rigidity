-- Lean 4.30.0-rc2. Same uniform matrix, actual crossings and arbitrarily many added even crossings.
import GuardDualPass
namespace GuardDualLift
open GuardDualTable GuardDualShift GuardDualCross GuardDualPass
open GateTest Finset Classical Filter FloorVisits ForestGateFamily ForestDualGate IslandPortGateDest
open ForestBucketGrid ForestBucketBudget ForestLateScale
open CrossScale (run)
noncomputable section
variable {n : ℕ}
def radius (n : ℕ) := 2^(height n-cut n 0)
def Long (F : Data n) := ∀ j l,F.h l+9≤F.h j → ∀ m B, 2^height n≤B →
    B<2^m*F.z j → B<2^m*F.v l →
    ∃ z v t u, Landing B (2^m*F.z j) z t ∧ Landing B (2^m*F.v l) v u ∧
      Converges z ∧ ¬Converges v ∧
      (B<2^(cut n 0+1)*(z-v) ∨ B<2^(cut n 0+1)*(v-z)) ∧
      ∀ i≤t,∀ q≤u, Away (2^(min (m-i) (m-q))*radius n) (run (2^m*F.z j) i) (run (2^m*F.v l) q)
theorem lift {F : Data n} (d : Ok F) (e : GuardDualControl.Free (radius n) F) : Long F := by
  intro j l h m B f g b
  have hi (k) : 2^height n<X F k := by
    obtain ⟨r,w,_⟩ := d.2 k
    have z := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp w).1)).2.1
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (show height n<F.h k by
      have := r.1;unfold height;omega)).trans_le z
  have side {x y m} (p : Landing (2^height n) x y m) (v : 2^height n<x) : 2^height n<2*y := by
    apply highSide p
    cases m with
    | zero => have z : x=y := p.1;have := p.2.1;omega
    | succ m => omega
  obtain ⟨_,_,p,_,_,_,a,_⟩ := d.2 j
  obtain ⟨_,_,q0,q,_,_,_,c⟩ := d.2 l
  obtain ⟨z,v,t,u,L,R,C,D,H⟩ := cross (e j l h) (side p (hi j))
    (side q ((hi l).trans (Nat.lt_succ_self _))) p.2.1 q.2.1 a c m B f g b
  refine ⟨z,v,t,u,L,R,C,D,?_,H⟩
  have bound {x y i} (l : Landing B (2^m*x) y i) (w : x≤2^height n) (r : B<2^m*x) :
      B<2*(2^(m-i)*2^height n) := by
    have s : i≤m := by
      by_contra! z
      have k := l.2.2 m z
      rw [PrimitiveRoots.halve] at k;omega
    have A : 0 < i := by
      cases i with
      | zero => have z : 2^m*x=y := l.1;have := l.2.1;omega
      | succ i => omega
    have Y := l.1
    rw [path s] at Y
    exact (highSide l A).trans_le (Nat.mul_le_mul_left _ (Y ▸ Nat.mul_le_mul_left (2^(m-i)) w))
  have V : B<2*(2^(min (m-t) (m-u))*2^height n) := by
    rcases le_total (m-t) (m-u) with r|r
    · rw [min_eq_left r];exact bound L p.2.1 g
    rw [min_eq_right r];exact bound R q.2.1 b
  have E : 2^height n ≤ 2^cut n 0 * radius n := by
    rw [radius,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have P := H t le_rfl u le_rfl
  rw [L.1,R.1] at P
  let A := 2^(min (m-t) (m-u))
  have J (x : ℕ) (s : A*radius n≤x) : B<2^(cut n 0+1)*x := by
    rw [pow_succ']
    apply V.trans_le
    change 2*(A*2^height n)≤_
    linarith only [Nat.mul_le_mul_left A E,Nat.mul_le_mul_left (2^cut n 0) s]
  rcases P with r|r
  · right;apply J;unfold A;omega
  left;apply J;unfold A;omega
theorem budget (a : 2^128≤n) :
    ((n+1)^2*(3*(radius n+1)))*2^(charge n+2)≤2^bits n := by
  rw [show charge n+2=charge n+1+1 by omega,pow_succ' (2:ℕ) (charge n+1),← mul_assoc]
  apply le_trans _ (ForestLateScale.budget a)
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have k : (n+1)^2≤2^(2*(n+1)) := by
    rw [pow_mul'];exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  unfold cost
  rw [pow_add (2:ℕ) (_+_) 7,pow_add (2:ℕ) (height n-_)]
  change _≤radius n*2^(2*(n+1))*2^7
  have t : 1≤radius n := Nat.two_pow_pos _
  linarith only [Nat.mul_le_mul_right (3*(radius n+1)) k,
    Nat.mul_le_mul_right (2^(2*(n+1))) t,Nat.zero_le (radius n*2^(2*(n+1)))]
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Uniform S D ∧
      (∀ i∈S, ForestLateJoint.All (D i) ∧ Test (D i) ∧ Long (D i)) ∧
      2^bits n < (S.card+1)*2^(charge n+2) := by
  apply ((GuardDualPass.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,d,q⟩,a⟩
  obtain ⟨U,t,v,w,b⟩ := GuardDualControl.trim g.1 (radius n)
  refine ⟨U,D,ForestLateIntersect.restrict g t,fun i u => ⟨(d i (t u)).1,(d i (t u)).2,
    lift (v.1.1.1 i u) (w i u)⟩,?_⟩
  have z := budget a
  rw [show charge n+2=charge n+1+1 by omega,pow_succ 2 (charge n+1)] at z ⊢
  linarith only [z,q,Nat.mul_le_mul_right (2^(charge n+1)) b]
#print axioms forced
end
end GuardDualLift
