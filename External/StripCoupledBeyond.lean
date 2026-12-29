-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledOver
namespace StripCoupledBeyond
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide StripCoupledOver
theorem skew (p : 2^48≤j) (s : t∈pool j) (d : v∈pool j)
    (b : 0< i) (e : i≤40001*j) : odds (X j t) i<odds (X j v+1) i := by
  have l : odds (X j t) (4*j)=0 := by
    rw [X,show 2^(40000*j)+2^(4*j)*t=0+2^(4*j)*(2^(39996*j)+t) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,
      (DeepFork.shadow ..).1,(ExplicitStart.zeroPair _).2]
  have r : odds (X j v+1) (4*j)=2*j := by
    rw [X,show 2^(40000*j)+2^(4*j)*v+1=1+2^(4*j)*(2^(39996*j)+v) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,(DeepFork.shadow ..).1,
      show 4*j=2*(2*j) by omega,(ExplicitStart.onePair _).2]
  by_cases q : i≤4*j
  · have a := ChargeLanding.splitOdds (X j t) i (4*j-i)
    rw [Nat.add_sub_of_le q] at a
    have w := ChargeLanding.splitOdds (X j v+1) 1 (i-1)
    rw [Nat.add_sub_of_le b,odds.eq_2 _ 0,run,odds] at w
    have t0 : X j v%2=0 := by
      rw [X,show 40000*j=40000*j-1+1 by omega,show 4*j=4*j-1+1 by omega,
        pow_succ',pow_succ',mul_assoc];omega
    omega
  have a := regular s (by decide : 0≤1)
  have w := regular d (by decide : 1≤1)
  rw [Nat.add_zero] at a
  unfold StripMany.Normal StripNoise.deviant at a w
  push Not at a w
  let m := min i (40000*j)
  have E := ChargeLanding.splitOdds (X j t) m (i-m)
  have F := ChargeLanding.splitOdds (X j v+1) m (i-m)
  have G := ForestGateFiber.oddCount (run (X j t) m) (i-m)
  rw [Nat.add_sub_of_le (min_le_left ..)] at E F
  have A := a (m-4*j) (by omega)
  have D := w (m-4*j) (by omega)
  have U := ChargeLanding.splitOdds (X j t) (4*j) (m-4*j)
  have V := ChargeLanding.splitOdds (X j v+1) (4*j) (m-4*j)
  rw [Nat.add_sub_of_le (by omega : 4*j≤ m)] at U V
  have := slim p
  omega

theorem apart (p : 2^48≤j) (s : t∈pool j) (d : v∈pool j)
    (h : t/2^(8276*j)=v/2^(8276*j))
    (a : m≤40001*j) (b : n≤40001*j) : run (X j t) m≠run (X j v+1) n := by
  have l := band p s (by decide : 0≤1)
  rw [add_zero] at l
  have r := band p d (by decide : 1≤1)
  have e0 := StripCoupledDual.box h 0
  have e1 := StripCoupledDual.box h.symm 0
  have v0 := Nat.pow_le_pow_right (by decide : 0<2) (show 8280*j+1≤10000*j by omega)
  rw [pow_succ] at v0
  have := Nat.two_pow_pos (8280*j)
  intro e
  have eq : m=n ∧ odds (X j t) m=odds (X j v+1) n := by
    rcases le_total m n with o|o
    · exact clock p l r o b (by omega) (by omega) e
    obtain ⟨i,y⟩ := clock p r l o a (by omega) (by omega) e.symm
    exact ⟨i.symm,y.symm⟩
  obtain ⟨rfl,g⟩ := eq
  rcases Nat.eq_zero_or_pos m with rfl|mp
  · rw [run,run,X,X,show 4*j=4*j-1+1 by omega,pow_succ' 2 (4*j-1),
      mul_assoc 2 _ t,mul_assoc 2 _ v] at e;omega
  exact (skew p s d mp a).ne g

open StripCoupledGroup StripCoupledSpaced StripCoupledDelay StripCoupledEscape
def Safe (j : ℕ) (V : Finset ℕ) :=
  ∀ i∈V,∀ k∈V,∀ m≤40001*j,∀ n≤40001*j,run (X j i) m≠run (X j k+1) n

theorem shell (p : 2^48≤j) (s : i∈pool j) :
    2^(40000*j)≤X j i ∧ X j i+1<2^(40000*j+1) := by
  have q := Nat.mul_le_mul_left (2^(4*j)) (show i+1≤2^(39996*j) from (StripInterval.normal s).1)
  rw [Nat.mul_succ,←pow_add,show 4*j+39996*j=40000*j by omega] at q
  have := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 0<4*j)
  unfold X
  rw [pow_succ]
  omega

theorem model (p : 2^48≤j) :
    ∃ V⊆pool j,2^(8071*j)<V.card ∧ Spaced j V ∧ Common j (31720*j) V ∧ Safe j V ∧ Late j V ∧
      (∃ U⊆V,2^(3385*j)<U.card ∧ Common j (36400*j) U) ∧
      ∃ S⊆V,2^(7*j)<S.card ∧ delay j S ∧
      ∀ L R : ℕ,∃ u,R<u ∧ Long j L (2^(40000*j)*u) V S := by
  obtain ⟨W,g,l,c,a,r,w⟩ := many p
  have t : Fintype.card (Fin (2^(197*j)))*2^(8071*j)<W.card := by
    rw [Fintype.card_fin,←pow_add,show 197*j+8071*j=8268*j by omega]
    exact l
  obtain ⟨V,x,v,f⟩ := pick (StripCoupledDual.bit (197*j)) t
  have o (i) (I : i∈V) (k) (K : k∈V) : i%2^(197*j)=k%2^(197*j) := congrArg Fin.val (f i I k K)
  have p0 (i) (I : i∈V) (k) (K : k∈V) := w i (x I) k (x K)
  have s := x.trans g
  have A : Avoid j V := fun _ I _ K => a _ (x I) _ (x K)
  have C : Common j (31720*j) V := by
    intro a u
    obtain ⟨l,d,z,b,q⟩ := c a u
    exact ⟨l,d,z,b,fun i I => q i (x I)⟩
  obtain ⟨S,d,q,y⟩ := trim p s v p0 o
  exact ⟨V,s,v,spaced p o,C,(fun _ I _ K _ u _ v => apart p (s I) (s K) (p0 _ I _ K) u v),late p s,StripCoupledNested.budget p s (by rw [show 4686*j+3385*j=8071*j by omega];exact v) C p0,
    S,d,q,y,shift p s C (card_pos.mp ((Nat.two_pow_pos _).trans v)) A d y⟩

#print axioms skew
#print axioms apart
#print axioms shell
#print axioms model
end
end StripCoupledBeyond
