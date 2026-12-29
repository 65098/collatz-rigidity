-- Lean 4.30.0-rc2. Four past tables including the hub. The terminal table is separate.
import StripPoolBound
import ForestQuietLarge
namespace StripPoolPast
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope StripPoolAfter
noncomputable section
variable {n a i y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
def leftOver (n : ℕ) := 2^(880*height n/1000)
def side (n : ℕ) := 2^(768*height n/1000)
def keep (n : ℕ) := 2^(768*height n/1000+8*(n+1)+1)
def bitsPaid (n : ℕ) := 37*height n/1000+2
def Before (f : ℕ → Sample n) (a i : ℕ) (E : Finset ℕ) :=
  a∈E ∧ E.card=4 ∧ ∀ j∈E,j < i ∧ key (F f j)=key (F f i)

theorem rates (a0 : 2^128≤n) :
    3*2≤demand n-demand n/2 ∧ count n≤2^bitsPaid n*(demand n-demand n/2) ∧ precision n+1≤cut n ∧
    2^((precision n+2)*4)*keep n*2^(3*(bitsPaid n+1))≤leftOver n := by
  have h : 10000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a0
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have t : 16≤demand n :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤15*height n/1000 by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · have h0 : count n*2 ≤ 2^bitsPaid n*demand n := by
      unfold count bitsPaid demand
      rw [←pow_succ,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have t0 := h0.trans (Nat.mul_le_mul_left (2^bitsPaid n)
      (show demand n≤(demand n-demand n/2)*2 by omega))
    rw [←mul_assoc] at t0
    exact Nat.le_of_mul_le_mul_right t0 (by decide)
  · unfold precision cut height
    unfold height at h
    omega
  unfold leftOver keep precision bitsPaid
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tablesAvoid (a0 : 2^128≤n) (q : i<count n) (g : good f i)
    (v : ∀ y∈V,y∈debit f i a) (l : leftOver n<V.card)
    (L : ℕ → Finset ℕ) (c : ∀ y∈V,(L y).card<demand n/2) :
    ∃ E, Before f a i E ∧ ∃ W⊆V,2^((precision n+2)*E.card)*keep n<W.card ∧
      (∀ y∈W,∀ j∈E,y∈debit f i j) ∧ ∀ y∈W,∀ j∈E,j≠a → j∉L y := by
  let T := fun y => ((seen f i y).erase a) \ L y
  obtain ⟨h,b,_,d⟩ := rates a0
  have t (y) (Y : y∈V) : T y⊆range (count n) ∧ demand n-demand n/2≤(T y).card := by
    obtain ⟨p,s⟩ := mem_filter.mp (v y Y)
    refine ⟨sdiff_subset.trans ((erase_subset ..).trans ((filter_subset ..).trans (range_mono q.le))),?_⟩
    have := g y p
    have := card_erase_of_mem s
    have := c y Y
    have l0 := card_le_card_sdiff_add_card (s:=(seen f i y).erase a) (t:=L y)
    unfold T
    omega
  have pos : 0<V.card := (Nat.two_pow_pos _).trans l
  obtain ⟨F0,_,e,W,w,u,r0⟩ := ForestCommonMany.many V (range (count n)) T
    (demand n-demand n/2) (bitsPaid n) 3 pos h (by omega) (by rwa [card_range]) t
  have u0 := Nat.lt_of_mul_lt_mul_right ((d.trans_lt l).trans_le u)
  obtain ⟨y,Y⟩ := card_pos.mp (show 0<W.card by omega)
  have core (x) (X : x∈W) (j) (p : j∈insert a F0) : x∈debit f i j := by
    rcases mem_insert.mp p with rfl|z
    · exact v x (w X)
    exact mem_filter.mpr ⟨(mem_filter.mp (v x (w X))).1,(mem_erase.mp (mem_sdiff.mp (r0 x X z)).1).2⟩
  have no : a∉F0 := fun he => (mem_erase.mp (mem_sdiff.mp (r0 y Y he)).1).1 rfl
  have size : (insert a F0).card=4 := by rw [card_insert_of_notMem no,e]
  refine ⟨insert a F0,⟨mem_insert_self ..,size,?_⟩,W,w,by rw [size];exact u0,core,?_⟩
  · intro j u
    obtain ⟨k,h1,_⟩ := mem_filter.mp (mem_filter.mp (core y Y j u)).2
    exact ⟨mem_range.mp k,h1⟩
  intro x X j J ne
  exact (mem_sdiff.mp (r0 x X ((mem_insert.mp J).resolve_left ne))).2

theorem tables (a0 : 2^128≤n) (q : i<count n) (g : good f i)
    (v : ∀ y∈V,y∈debit f i a) (l : leftOver n<V.card) :
    ∃ E, Before f a i E ∧ ∃ W⊆V,2^((precision n+2)*E.card)*keep n<W.card ∧
      ∀ y∈W,∀ j∈E,y∈debit f i j := by
  have k := (rates a0).1
  obtain ⟨E,b,W,w,c,h,_⟩ := tablesAvoid a0 q g v l (fun _ => ∅) (by simp;omega)
  exact ⟨E,b,W,w,c,h⟩
#print axioms tablesAvoid
#print axioms rates
#print axioms tables
end
end StripPoolPast

