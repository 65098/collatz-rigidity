-- Lean 4.30.0-rc2. Many whole-row words have a high degree on the same protected family.
import StripPoolPolicy
import ForestDenseCount
namespace StripPoolDense
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy IslandPortRatioPoolWord ForestPoolPairs
open IslandPortRatioPalette IslandPortRatioPoolRange
noncomputable section
variable {n : ℕ}
theorem extract (a : 2^128≤n) {f : ℕ → Pair n}
    (p : ∀ i<count n,real (f i)) :
    ∃ W⊆range (count n),2^(46*height n/1000)<W.card ∧
      ∀ i∈W,∀ j∈W,key (f i)=key (f j) := by
  let V := range (count n)
  let T := fun c => V.filter fun i => key (f i)=c
  have m : (colors n).card*2^(46*height n/1000)<V.card := by
    unfold V count
    rw [card_range]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (size a))
    rw [←pow_add]
    have h : 10000≤height n := by
      have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold height;omega
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have c : V⊆(colors n).biUnion T := fun i h =>
    mem_biUnion.mpr ⟨_,member a (p i (mem_range.mp h)),mem_filter.mpr ⟨h,rfl⟩⟩
  have e : ∃ c∈colors n,2^(46*height n/1000)<(T c).card := by
    by_contra! e
    apply m.not_ge
    apply (card_le_card c).trans
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum e
  obtain ⟨c0,_,b⟩ := e
  exact ⟨T c0,filter_subset ..,b,fun i u j r =>
    (mem_filter.mp u).2.trans (mem_filter.mp r).2.symm⟩


def deg (n : ℕ) := 2^(height n/200)
def hits (f : ℕ → Pair n) (W : Finset ℕ) (y : ℕ) := W.filter fun i => y∈words (f i)
theorem heavy (a : 2^128≤n) {f : ℕ → Pair n} {V : Finset ℕ}
    (h : 2^(46*height n/1000)<V.card) (p : ∀ i∈V,real (f i)) :
    ∃ Y : Finset ℕ, N n-1≤2*Y.card ∧
      ∀ y∈Y, deg n+(n+1)*2<(hits f V y).card := by
  have z := slack a
  have H : 10000≤height n := by
    have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
    unfold height;omega
  have r : 2^(97*height n/100-1)≤N n-1 := by
    have q := Nat.two_pow_pos (97*height n/100-1)
    unfold N
    conv_rhs => rw [show 97*height n/100=97*height n/100-1+1 by omega,pow_succ]
    omega
  let t := 4*height n/100-1
  have b : (range (2^bits n)).card≤2^t*(N n-1) := by
    rw [card_range]
    apply le_trans _ (Nat.mul_le_mul_left _ r)
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have c : bits n≤height n+((n+2)^6-(n+1)^6)+1 := by unfold bits cut;omega
    unfold StripPreSpan.g at z
    unfold t;omega
  let Y := range (2^bits n)
  have e := ForestDenseCount.many V V Y (fun i => words (f i)) _ _ ((Nat.two_pow_pos _).trans h)
    Subset.rfl (Nat.le_add_right _ _) b (fun i u => supply a (p i u))
  refine ⟨_,e,?_⟩
  intro y u
  apply lt_of_le_of_lt _ (mem_filter.mp u).2
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply le_trans _ h.le
  have e0 : 1000*(n+10)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a z H r b e h p u
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have e1 : (n+1)*2≤deg n := by
    apply (Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self : n+1<2^(n+1)).le).trans
    rw [←pow_succ];apply Nat.pow_le_pow_right (by decide);omega
  apply (Nat.mul_le_mul_right _ (Nat.add_le_add_left e1 (deg n))).trans
  rw [← mul_two,deg,←pow_succ,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold t;omega

#print axioms extract
#print axioms heavy
end
end StripPoolDense
