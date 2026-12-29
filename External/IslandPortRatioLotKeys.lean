-- Lean 4.30.0-rc2. Select a paid pivot in every Twin sample before fixing the palette.
import IslandPortRatioLot
import IslandPortRatioPoolSplit
namespace IslandPortRatioLotKeys
open IslandPortRatioLot IslandPortRatioOrdered StripPoolBeyond
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs
open IslandPortRatioPoolMatch IslandPortRatioPalette
noncomputable section
variable {n : ℕ}
def asPair (Q : FanData n) (v : ℕ) : Pair n :=
  ⟨Q.U,Q.F,Q.j,Q.r,Q.k,Q.L,Q.R,Q.z,Q.D,v⟩
theorem picked {S : Sample n} (p : Valid S) (t : Twin S) :
    ∃ v,real (asPair S.1 v) ∧ (v,(S.1.D v).i)∈S.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,T,_,u,e⟩ := t
  obtain ⟨v,r⟩ := card_pos.mp (show 0<T.card by rw [u];exact Nat.succ_pos _)
  have m := (e v r).1
  exact ⟨v,⟨p.1.2,p.1.1,(p.2 _ m).1⟩,m⟩
theorem extract (a : 2^128≤n) {f : ℕ → Pair n}
    (p : ∀ i<countB n,real (f i)) :
    ∃ W⊆range (countB n),2^(98*height n/100)<W.card ∧
      ∀ i∈W,∀ j∈W,key (f i)=key (f j) := by
  let V := range (countB n)
  let T := fun c => V.filter fun i => key (f i)=c
  have m : (colors n).card*2^(98*height n/100)<V.card := by
    unfold V countB
    rw [card_range]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (size a))
    rw [←pow_add]
    have h : 10000≤height n := by
      have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold height;omega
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


theorem pivots (a : 2^128≤n) {f : ℕ → Sample n} (p : Ordered (countB n) Twin f) :
    ∃ v : ℕ → ℕ, ∃ W⊆range (countB n),2^(98*height n/100)<W.card ∧
      (∀ i∈W,real (asPair (f i).1 (v i)) ∧ (v i,((f i).1.D (v i)).i)∈(f i).2) ∧
      ∀ i∈W,∀ j∈W,key (asPair (f i).1 (v i))=key (asPair (f j).1 (v j)) := by
  choose! v h using fun i t => picked (p.1 i t).1 (p.1 i t).2
  obtain ⟨W,b,u,e⟩ := extract a (f:=fun i => asPair (f i).1 (v i)) (fun i t => (h i t).1)
  exact ⟨v,W,b,u,fun i t => h i (mem_range.mp (b t)),e⟩
#print axioms pivots
end
end IslandPortRatioLotKeys
