-- Lean 4.30.0-rc2. Synchronize the target at the latest injective time.
import GuardLinkSharpBudget
namespace GuardLinkSharpReach
open GuardLinkSharpSelect GuardLinkSharpGroups GuardLinkSharpCount
open ForestGateFamily GuardDualTable GuardDualSlope IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open GuardLinkSharpBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {R : Finset ℕ}
def stopAt (n : ℕ) := start n + GuardLinkSharpBall.gap n

theorem unique (p : RowSet D R) {i j : ℕ} (I : i∈R) (J : j∈R)
    {l k : Fin (n+1)} {b c : Bool}
    (e : run (out (D i) l b) (stopAt n)=run (out (D j) k c) (stopAt n)) : i=j := by
  by_contra ne
  have t : stopAt n≤height n := by unfold stopAt start GuardLinkSharpBall.gap;omega
  apply (not_le.mpr (p i I j J ne l b k c _ t _ t e).2)
  rw [←card_range (GuardLinkSharpBall.gap n)]
  apply card_le_card
  intro x X
  apply mem_range.mpr
  by_contra! h
  apply (mem_filter.mp X).2
  have a : start n+x=stopAt n+(x-GuardLinkSharpBall.gap n) := by unfold stopAt;omega
  rw [a,shifted,shifted,e]

def Touch (D : ℕ → Data n) (T i j : ℕ) :=
  ∃ l b k c,∃ t≤T,∃ u≤stopAt n,run (out (D i) l b) t=run (out (D j) k c) u

def fee (n T : ℕ) := (n+1)*2*(T+stopAt n+1)
theorem degree (p : RowSet D R) (T i : ℕ) :
    (R.filter (Touch D T i)).card≤fee n T := by
  let S := R.filter (Touch D T i)
  let A := (Fin (n+1) × Bool) × Fin (T+stopAt n+1)
  let f := fun a : A => run (out (D i) a.1.1 a.1.2) a.2.val
  have h (j) (J : j∈S) : ∃ a : A,∃ k c,f a=run (out (D j) k c) (stopAt n) := by
    obtain ⟨_,l,b,k,c,t,H,u,U,e⟩ := mem_filter.mp J
    refine ⟨((l,b),⟨t+(stopAt n-u),by omega⟩),k,c,?_⟩
    change run _ (t+_) = _
    rw [shifted,e,←shifted,Nat.add_sub_of_le U]
  choose! a k c e using h
  have inj : Set.InjOn a S := by
    intro x X y Y g
    exact unique p (mem_filter.mp X).1 (mem_filter.mp Y).1
      ((e x X).symm.trans ((congrArg f g).trans (e y Y)))
  change S.card≤_
  rw [←card_image_of_injOn inj]
  apply (card_le_univ _).trans
  simp [A,fee]

theorem select (p : RowSet D R) (T r : ℕ) (h : (2*fee n T+1)*r<R.card) :
    ∃ U⊆R,r<U.card ∧ ∀ i∈U,∀ j∈U,i≠j → ¬Touch D T i j :=
  ForestSharpGraph.thin R (Touch D T) _ _ (fun i _ => degree p T i) h
#print axioms select
end
end GuardLinkSharpReach
