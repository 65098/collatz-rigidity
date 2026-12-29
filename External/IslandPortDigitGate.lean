-- Lean 4.30.0-rc2. Inclusive separation to the common block landing, even for lag one.
import StripGateClock
import IslandPortDigitCut
namespace IslandPortDigitGate
open StripGateClock GuardSourceTower CrossScale Clock24 FloorVisits GateTest Finset Classical
noncomputable section

def pool (j : ℕ) := Good j \ IslandPortDigitCut.bad j
theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable (scaled pool) := by
  rw [StripGateClock.criterion]
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ a
    intro h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card sdiff_subset)) (by positivity)) (by positivity)
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _
    (a.add (IslandPortDigitCut.paid.mul_left 8))
  intro h
  have q : Good h ⊆ pool h ∪ IslandPortDigitCut.bad h := by
    intro x m
    by_cases v : x∈IslandPortDigitCut.bad h
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,v⟩)
  have c : ((Good h).card:ℝ) ≤ (pool h).card+(IslandPortDigitCut.bad h).card := by
    exact_mod_cast (card_le_card q).trans (card_union_le _ _)
  have e : scaled IslandPortDigitCut.bad h ≤ 8*mass IslandPortDigitCut.bad h := by
    apply (cost _ _).trans
    unfold mass
    rw [pow_succ]
    exact le_of_eq (by ring)
  apply le_trans _ (add_le_add le_rfl e)
  unfold scaled
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)

theorem separated {j k y m t : ℕ} (h : y∈pool j)
    (l : k<j) (b : j≤2*k) (w : 1000000≤j)
    (u : m≤6*j) (v : t≤6*k)
    (h1 : ∀ i<m, 2^(j/20)<run y i)
    (h2 : ∀ i<t, 2^(k/20)<run (y%2^(k+1)) i) :
    run y m≠run (y%2^(k+1)) t := by
  obtain ⟨a,f⟩ := mem_sdiff.mp h
  obtain ⟨r,s,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1
  have c := mem_range.mp r
  rw [← pow_succ'] at c
  have z (n : ℕ) (hn : 24≤n) : 3072*(n+1)<2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have p := z (j/512) (by omega)
  intro hit
  rcases IslandPortDigitCut.low (n:=j/512) c s f (by omega) (by omega) l (by omega)
      (by omega) (by omega) hit with ⟨i,g,_,d⟩|⟨i,g,_,d⟩
  · have := (Nat.pow_le_pow_right (by decide : 0<2) (show 11*(j/512)≤j/20 by omega)).trans_lt (h1 i g)
    omega
  have := (Nat.pow_le_pow_right (by decide : 0<2) (show 11*(j/512)≤k/20 by omega)).trans_lt (h2 i g)
  omega

theorem block {q j k y z z' m t : ℕ} (h : y∈pool j)
    (a : j∈Ico (q^2) ((q+1)^2)) (c : k∈Ico (q^2) ((q+1)^2))
    (l : k<j) (w : 1000000≤k)
    (p : Landing (2^gate q) y z m) (r : Landing (2^gate q) (y%2^(k+1)) z' t)
    (u : m≤6*j) (v : t≤6*k) :
    ∀ i≤m, ∀ s≤t, run y i≠run (y%2^(k+1)) s := by
  have b : j≤2*k := by
    have := (mem_Ico.mp a).2
    have := (mem_Ico.mp c).1
    have : 3≤q := by by_contra! e;nlinarith
    nlinarith
  intro i hi s hs
  exact separated h l b (by omega) (hi.trans u) (hs.trans v)
    (fun d hd => (Nat.pow_le_pow_right (by decide) (gate_range a (by omega)).1).trans_lt
      (p.2.2 d (hd.trans_le hi)))
    (fun d hd => (Nat.pow_le_pow_right (by decide) (gate_range c w).1).trans_lt
      (r.2.2 d (hd.trans_le hs)))
#print axioms criterion
#print axioms block
end
end IslandPortDigitGate
