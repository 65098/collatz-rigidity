-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledBase
namespace StripCoupledApart
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledBase
theorem skew (p : 256≤j) (s : t∈pool j) (d : v∈pool j)
    (b : 0< i) (e : i≤1840*j) : odds (X j t) i<odds (X j v+1) i := by
  have l : odds (X j t) (40*j)=0 := by
    rw [X,show 2^(4000*j)+2^(40*j)*t=0+2^(40*j)*(2^(3960*j)+t) by
      rw [mul_add,←pow_add,show 40*j+3960*j=4000*j by omega];omega,
      (DeepFork.shadow ..).1,(ExplicitStart.zeroPair _).2]
  have r : odds (X j v+1) (40*j)=20*j := by
    rw [X,show 2^(4000*j)+2^(40*j)*v+1=1+2^(40*j)*(2^(3960*j)+v) by
      rw [mul_add,←pow_add,show 40*j+3960*j=4000*j by omega];omega,(DeepFork.shadow ..).1,
      show 40*j=2*(20*j) by omega,(ExplicitStart.onePair _).2]
  by_cases q : i≤40*j
  · have a := ChargeLanding.splitOdds (X j t) i (40*j-i)
    rw [Nat.add_sub_of_le q] at a
    have w := ChargeLanding.splitOdds (X j v+1) 1 (i-1)
    rw [Nat.add_sub_of_le b,odds.eq_2 _ 0,run,odds] at w
    have t0 : X j v%2=0 := by
      rw [X,show 4000*j=4000*j-1+1 by omega,show 40*j=40*j-1+1 by omega,
        pow_succ',pow_succ',mul_assoc];omega
    omega
  have a := regular s (by decide : 0≤1)
  have w := regular d (by decide : 1≤1)
  rw [Nat.add_zero] at a
  unfold GuardClockTail.breach at a w
  push Not at a w
  have A := a (i-40*j) (by omega)
  have D := w (i-40*j) (by omega)
  have U := ChargeLanding.splitOdds (X j t) (40*j) (i-40*j)
  have V := ChargeLanding.splitOdds (X j v+1) (40*j) (i-40*j)
  rw [Nat.add_sub_of_le (by omega : 40*j≤ i)] at U V
  omega

theorem sync (p : 256≤j) (x0 : 2^(4000*j)≤x) (x1 : x≤2^(4000*j)+2^(1840*j))
    (y0 : 2^(4000*j)≤y) (y1 : y≤2^(4000*j)+2^(1840*j))
    (g : m≤n) (h : n≤1840*j) (w : run x m=run y n) :
    m=n ∧ odds x m=odds y n := by
  let L := 1840*j
  let R := (1+L)*2^(1+L+1)
  let U := 2^(1850*j)
  have small : R+2^(1840*j)≤U := by
    have b : R≤2^(1850*j-1) := by
      have c : 1+L≤2^j := by unfold L;have := little p;omega
      apply (Nat.mul_le_mul_right _ c).trans
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold L;omega)
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1840*j≤1850*j-1 by omega)
    unfold U;rw [show 1850*j=1850*j-1+1 by omega,pow_succ];omega
  have d : 2^L*U<2^(4000*j) := by
    unfold U L;rw [←pow_add];exact Nat.pow_lt_pow_right (by decide) (by omega)
  have c (x i : ℕ) (b : i<1) : ¬IslandRestart.Hit 1 x i := by
    rw [show i=0 by omega];simp [IslandRestart.Hit,odds]
  obtain ⟨v,b,_⟩ := StripCross.collision (D:=1) (i:=1) (L:=L) (R:=R) (B:=U)
    (by decide) (c x) (c y) g (by unfold L;omega) (by unfold L;omega) le_rfl
    (by omega) (by omega) (d.trans_le x0) (d.trans_le y0) w
  exact ⟨v,b⟩

theorem apart (p : 256≤j) (s : t∈pool j) (d : v∈pool j)
    (a : m≤1840*j) (b : n≤1840*j) : run (X j t) m≠run (X j v+1) n := by
  obtain ⟨l,r,_⟩ := init (by decide : 0≤1) (mem_range.mp (mem_sdiff.mp s).1)
  obtain ⟨u,w,_⟩ := init (by decide : 1≤1) (mem_range.mp (mem_sdiff.mp d).1)
  rw [Nat.add_zero] at l r
  intro e
  have eq : m=n ∧ odds (X j t) m=odds (X j v+1) n := by
    rcases le_total m n with o|o
    · exact sync p l r u w o b e
    obtain ⟨i,y⟩ := sync p u w l r o a e.symm
    exact ⟨i.symm,y.symm⟩
  obtain ⟨rfl,h⟩ := eq
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · rw [run,run,X,X,show 40*j=40*j-1+1 by omega,pow_succ' 2 (40*j-1),
      mul_assoc 2 _ t,mul_assoc 2 _ v] at e;omega
  exact (skew p s d mp a).ne h
#print axioms apart
#print axioms skew
end
end StripCoupledApart
