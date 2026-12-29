import RapidCut
namespace RapidPath
open CrossScale Clock24 FloorVisits PortResidualMask RapidCut IslandPortRatioRelayFiber
noncomputable section
variable {n x i b h t : ℕ}

theorem logarithm (n : ℕ) : scale n ≤ 9*n.log2+50 := by
  have t : 0<level n := by unfold level fee steps;positivity
  let v := n.log2+5
  have p : steps n ≤ 2^v := by
    have a : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [pow_succ] at a
    unfold steps v
    rw [pow_add];omega
  have u : n+1 ≤ 2^v := by unfold steps at p;omega
  have l : level n ≤ 2^(4+9*v) := by
    unfold level fee
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 u)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left p 3)) u)
        (Nat.pow_le_pow_left u 4))).trans
    rw [pow_add 2 4 (9*v),pow_mul' 2 9 v]
    exact le_of_eq (by ring)
  have logle {x i : ℕ} (hp : 0<x) (f : x≤2^i) : x.log2 ≤ i :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le hp.ne').trans f)
  have y := logle t l
  unfold scale
  unfold v at y
  omega

theorem ample (p : 2^60 ≤ n) : 1000000000000*scale n ≤ n := by
  have e (j : ℕ) (a : 60 ≤ j) : 1000000000000*(9*j+50) ≤ 2^j := by
    induction j,a using Nat.le_induction with
    | base => decide
    | succ j a ih => rw [pow_succ];omega
  have z : n≠0 := by omega
  exact (Nat.mul_le_mul_left _ (logarithm n)).trans
    ((e _ ((Nat.le_log2 z).mpr p)).trans (Nat.log2_self_le z))

theorem cap (p : 2^60 ≤ n) : 2*charge n n ≤ 969*n := by
  have t := ample p
  unfold charge pivot;omega

theorem big (n : ℕ) : 10*n+1 ≤ 2^scale n := by
  have h : 10*n+1 ≤ level n := by
    unfold level fee steps
    have a : 1 ≤ (5*n+1)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have b : 1 ≤ (n+1)^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 a)
      (show 1 ≤ n+1 by omega)) b
    nlinarith only [Nat.mul_le_mul_left (4*(n+1)) v,Nat.zero_le n]
  exact h.trans Nat.lt_log2_self.le

theorem enter (a : x ≤ 2^n) (e : x ∉ blocked n) (r : bottom n ≤ b)
    (u : h ≤ n) (g : run x i ≤ 2^h) (w : 100*i+charge n h ≤ 500*n) :
    ∃ j, 100*j ≤ 100*i+charge n h ∧ run x j ≤ 2^b := by
  induction h using Nat.strong_induction_on generalizing i with
  | h h ih =>
    by_cases d : h ≤ b
    · exact ⟨i,by omega,g.trans (Nat.pow_le_pow_right (by decide) d)⟩
    obtain ⟨j,v,l⟩ := FloorUnion.least (P:=fun j => run x j ≤ 2^h) ⟨i,g⟩
    have f := l i g
    by_cases q : run x j ≤ 2^(h-1)
    · have m : charge n (h-1) ≤ charge n h := by unfold charge;omega
      obtain ⟨t,o,k⟩ := ih (h-1) (by omega) (by omega) q (by omega)
      exact ⟨t,by omega,k⟩
    have y : Landing (2^h) x (run x j) j :=
      ⟨rfl,v,fun k m => Nat.lt_of_not_ge (fun z => (l k z).not_gt m)⟩
    have z := DensityDescent.regular a e u y (by omega) (by omega)
    have bnd : bottom n ≤ h := by omega
    obtain ⟨s,o⟩ := payment bnd
    have p : run x (j+h) ≤ 2^(RapidCut.next n h) := by
      rw [shifted];exact descent z bnd v
    obtain ⟨t,m,k⟩ := ih _ s (by omega) p (by omega)
    exact ⟨t,by omega,k⟩

theorem fast (p : 2^60 ≤ n) (a : x ≤ 2^n) (e : x ∉ blocked n) (r : bottom n ≤ b) :
    ∃ j, 200*j ≤ 969*n ∧ run x j ≤ 2^b := by
  have z := cap p
  obtain ⟨j,l,g⟩ := enter a e r le_rfl (show run x 0 ≤ 2^n from a) (by omega)
  exact ⟨j,by omega,g⟩

theorem landing (p : 2^60 ≤ n) (a : x ≤ 2^n) (e : x ∉ blocked n)
    (r : bottom n ≤ b) (l : 2^(b-1) ≤ x) :
    ∃ j, 200*j ≤ 969*n ∧ Landing (2^b) x (run x j) j ∧ 2^(b-1) ≤ run x j := by
  obtain ⟨i,w,g⟩ := fast p a e r
  obtain ⟨j,v,h⟩ := FloorUnion.least (P:=fun j => run x j ≤ 2^b) ⟨i,g⟩
  have m := h i g
  refine ⟨j,by omega,⟨rfl,v,fun k o => Nat.lt_of_not_ge (fun z => (h k z).not_gt o)⟩,?_⟩
  cases j with
  | zero => exact l
  | succ j =>
    have q : 2^b < run x j := Nat.lt_of_not_ge (fun z => (h j z).not_gt (Nat.lt_succ_self _))
    have z : b = (b-1)+1 := by unfold bottom at r;omega
    rw [z,pow_succ] at q
    rw [run];unfold T;split <;> omega
#print axioms landing
end
end RapidPath
