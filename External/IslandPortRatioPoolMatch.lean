-- Lean 4.30.0-rc2. All column tags agree while every detectable gap is absent.
import IslandPortRatioPoolRange
namespace IslandPortRatioPoolMatch
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical Filter GateTest
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioRelay StripTriStamp
noncomputable section
variable {n : ℕ}
def rowPort (x : Pair n) := x.D x.v
theorem link {x y : Pair n} (t : key x=key y) (j : Fin (n+1)) (b : Bool) :
    Nonempty (Link (rowPort x) (rowPort y) ((row x).h j)) := by
  have r : tag (row x) j=tag (row y) j :=
    congrArg (fun c : Key n => (c.2 j).2) t
  cases b
  · exact ⟨⟨j,j,false,false,rfl,congrArg (fun v : Tag => 3^v.1.1.2) r,
      congrArg (fun v : Tag => 2^v.1.1.1) r⟩⟩
  exact ⟨⟨j,j,true,true,rfl,congrArg (fun v : Tag => 3^v.1.2.2) r,
      congrArg (fun v : Tag => 2^v.1.2.1) r⟩⟩

theorem extract (a : 2^128≤n) {f : ℕ → Pair n}
    (p : ∀ i<StripPoolCharge.room n/2,real (f i)) :
    ∃ W⊆range (StripPoolCharge.room n/2),2^(98*height n/100)<W.card ∧
      ∀ i∈W,∀ j∈W,key (f i)=key (f j) := by
  let V := range (StripPoolCharge.room n/2)
  let T := fun c => V.filter fun i => key (f i)=c
  have m : (colors n).card*2^(98*height n/100)<V.card := by
    unfold V StripPoolCharge.room
    rw [card_range]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (size a))
    rw [←pow_add]
    have h : 10000≤height n := by
      have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold height;omega
    have y : 99*height n/100=99*height n/100-1+1 := by omega
    rw [y,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have c : V⊆(colors n).biUnion T := fun i h =>
    mem_biUnion.mpr ⟨_,member a (p i (mem_range.mp h)),mem_filter.mpr ⟨h,rfl⟩⟩
  have e : ∃ c∈colors n,2^(98*height n/100)<(T c).card := by
    by_contra! e
    apply m.not_ge
    apply (card_le_card c).trans
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum e
  obtain ⟨c0,_,b⟩ := e
  exact ⟨T c0,filter_subset ..,b,fun i u j r =>
    (mem_filter.mp u).2.trans (mem_filter.mp r).2.symm⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (f : ℕ → Pair n) (W : Finset ℕ),
      2^(98*height n/100)<W.card ∧ (∀ i∈W, real (f i)) ∧
      ∀ i∈W,∀ j∈W,i≠j →
        key (f i)=key (f j) ∧ ¬Around (f i).v (f j).v (tol n) ∧
        ∀ K h, InBlock K n → InBlock h n →
          16*(2:ℤ)^(h-K)+2 < |((f i).v:ℤ)-(f j).v| ∧
          ∀ s, |((f i).v:ℤ)-(f j).v|<(2:ℤ)^(s+1) → h-K+gap ((n+2)^6)+10≤s := by
  apply ((ForestPoolPairs.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨f,p,d⟩,a⟩
  obtain ⟨W,g,m,t⟩ := extract a (f:=f) fun i h => (p i h).1
  have e := fun i u => (p i (mem_range.mp (g u))).1
  refine ⟨f,W,m,e,?_⟩
  intro i u j v x
  have s := d i (mem_range.mp (g u)) j (mem_range.mp (g v)) x true true
  rw [(ends _ (e i u) a).2.2.1,(ends _ (e j v) a).2.2.1] at s
  exact ⟨t i u j v,s,fun _ _ q r => ⟨incompatible a q r s,fun _ o => beyond a s o q r⟩⟩
#print axioms forced
end
end IslandPortRatioPoolMatch
