-- Lean 4.30.0-rc2. One common row forces quantitative separation of every designated column.
import IslandPortRatioPoolJoint
namespace IslandPortRatioPoolSplit
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable GuardDualSlope
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical Filter GateTest
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioPoolMatch IslandPortRatioPoolWord
open IslandPortRatioAnnulus IslandPortRatioRelay StripTriStamp
noncomputable section
variable {n : ℕ} {P Q : Pair n}
def loss (n : ℕ) := (n+2)^6-(n+1)^6
def keep (n : ℕ) := g n-3-loss n-5
def atCol (P : Pair n) (j : Col n) (b : Bool) := out (row P) j b
def matchAt (t : key P=key Q) (j : Col n) (b : Bool) :
    Link (rowPort P) (rowPort Q) ((row P).h j) := by
  have r : tag (row P) j=tag (row Q) j :=
    congrArg (fun c : Key n => (c.2 j).2) t
  refine ⟨j,j,b,b,rfl,?_,?_⟩
  · cases b
    · exact congrArg (fun v : Tag => 3^v.1.1.2) r
    exact congrArg (fun v : Tag => 3^v.1.2.2) r
  cases b
  · exact congrArg (fun v : Tag => 2^v.1.1.1) r
  exact congrArg (fun v : Tag => 2^v.1.2.1) r

theorem separate (a : 2^128≤n) (p : real P) (q : real Q) (t : key P=key Q)
    (e : ¬Around P.v Q.v (tol n)) {x y : ℕ} (m : x∈rows P) (u : y∈rows Q)
    (s : ∀ j,(atRow P x).z j=(atRow Q y).z j ∧ (atRow P x).v j=(atRow Q y).v j)
    (j : Col n) (b : Bool) :
    (2:ℤ)^keep n < |(atCol P j b:ℤ)-atCol Q j b| := by
  have G := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have F := q.1.2.2.2.2.2.2.1 Q.v q.2.2
  have A : Valid (rowPort P) x := ⟨G.1.1.1.1,G.2.1,(mem_erase.mp m).2⟩
  have B : Valid (rowPort Q) y := ⟨F.1.1.1.1,F.2.1,(mem_erase.mp u).2⟩
  have r (k : Col n) (c : Bool) :
      |dz (rowPort P) x k c-dz (rowPort Q) y k c|=|(atCol P k c:ℤ)-atCol Q k c| := by
    have h : out (atRow P x) k c=out (atRow Q y) k c := by
      cases c;exact (s k).1;exact (s k).2
    have d (T : Pair n) (i) : dz (rowPort T) i k c=(out (atRow T i) k c:ℤ)-atCol T k c := by
      cases c <;> rfl
    rw [d,d,h,sub_sub_sub_cancel_left,abs_sub_comm]
  by_contra! h
  have w := reverse a A B (matchAt t j b)
  change _≤8*2^((row P).h j)*(|dz (rowPort P) x j b-dz (rowPort Q) y j b|+2) at w
  rw [r] at w
  have l := slack a
  have z : 2≤(2:ℤ)^keep n := by
    exact (pow_one (2:ℤ)).symm.le.trans (pow_le_pow_right₀ (by decide)
      (by unfold keep loss;omega : 1≤keep n))
  have o : Tight n ((row P).h j+keep n) (dx (rowPort P) x-dx (rowPort Q) y) := by
    unfold Tight;rw [pow_add]
    linarith only [w,mul_le_mul_of_nonneg_left h (show (0:ℤ)≤2^((row P).h j) by positivity),
      mul_le_mul_of_nonneg_left z (show (0:ℤ)≤2^((row P).h j) by positivity)]
  let k := (rowPort P).c
  have d := jump a A B (matchAt t k true) o
  change |dz (rowPort P) x k true-dz (rowPort Q) y k true|≤_ at d
  have c : k=(rowPort Q).c := congrArg (fun v : Key n => v.1.2.2) t
  have f : atCol Q k true=Q.v := by rw [c];exact (ends Q q a).2.2.1
  rw [r,show atCol P k true=P.v from (ends P p a).2.2.1,f] at d
  have U : Ok (row P) := G.2.2.1.1
  have t1 := (U.2 j).1.2
  have t2 := (U.2 k).1.1
  let d0 := (row P).h j+keep n-(row P).h k
  have v0 : d0+5≤g n-3 := by unfold d0 keep loss;omega
  have v1 := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) v0
  rw [pow_add] at v1
  have v2 : (1:ℤ)≤2^d0 := one_le_pow₀ (by decide)
  change _≤16*2^d0+2 at d
  linarith only [v1,v2,d,distant a e]
#print axioms separate
end
end IslandPortRatioPoolSplit
