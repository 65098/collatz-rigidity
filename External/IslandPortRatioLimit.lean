-- Lean 4.30.0-rc2. Independent obstruction to charging nearly all bits by deep tests.
import IslandPortRatioLive
import IslandPortOddFloor
namespace IslandPortRatioLimit
open IslandPortRatioFork IslandPortRatioReduced IslandPortRatioTree IslandPortRatioLive
open GuardDualTable GuardDualStrip ForestGateFamily GuardPackShape StripTriNetwork Finset Classical
open StripGateDual CrossScale Clock24
noncomputable section
def test (H x t : ℕ) := 0 < gap x t ∧ ∃ k : ℕ, H<2^k ∧ (2:ℤ)^(k+2) ∣ diff x (t+1)
def score (H x m : ℕ) := ((range m).filter (test H x)).card

theorem adjacent {H x t : ℕ} (l : t+1≤H) (a : test H x t) (b : test H x (t+1)) :
    run x (t+1)%2=0 := by
  obtain ⟨_,k,h,d⟩ := a
  obtain ⟨u,j,v,e⟩ := b
  have g : gap x (t+1)≤H := by
    have := ForestGateFiber.oddCount x (t+1)
    have := ForestGateFiber.oddCount (x+1) (t+1)
    unfold gap;omega
  have w : H<2^(min k j) := by rcases le_total k j with p|p; rwa [min_eq_left p]; rwa [min_eq_right p]
  exact (IslandPortRatioOrder.peel (k:=min k j)
    (dvd_trans (pow_dvd_pow 2 (by omega : min k j+2≤k+2)) d)
    (dvd_trans (pow_dvd_pow 2 (by omega : min k j+1≤j+2)) e) u (g.trans_lt w)).1

theorem budget (H x m : ℕ) (l : m≤H) :
    2*score H x m+odds x (m+1) ≤ 2*m+1+(if test H x m then 0 else 1) := by
  induction m with
  | zero => simp [score,odds];split <;> omega
  | succ t ih =>
    have r := ih (by omega)
    rw [odds]
    unfold score at *
    rw [range_add_one,filter_insert]
    by_cases a : test H x t <;> by_cases b : test H x (t+1)
    · have := adjacent l a b
      simp only [a,b,if_true,card_insert_of_notMem (show t∉(range t).filter (test H x) by simp)] at r ⊢
      omega
    all_goals simp only [a,b,if_true,if_false,card_insert_of_notMem (show t∉(range t).filter (test H x) by simp)] at r ⊢ <;> omega

theorem work {n : ℕ} (a : 5000≤n) {F : Data n} (d : Ok F) :
    base n≤4*odds (low F) (base n) := by
  obtain ⟨⟨s,v⟩,u,_⟩ := d.2 0
  have f := (mem_filter.mp (mem_filter.mp u).1).2
  unfold IslandLadderMass.exceptional at f
  have c := Nat.pow_le_pow_left (show 100*(n+2)≤101*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at c
  have b := Nat.pow_le_pow_left (show 5000≤n+1 by omega) 6
  obtain ⟨i,p,y,r⟩ := IslandLadder.ladder f 320 (by omega)
  have z := IslandPortOddFloor.length (k:=320*(F.h 0/2048)) (show IslandRestart.First 0 (X F 0) 0 by
    simp [IslandRestart.First,IslandRestart.Hit,odds]) (by simpa using p : IslandRestart.First (0+320*(F.h 0/2048)) (X F 0) i)
  have q : i≤base n := by unfold base;omega
  have e : X F 0%2^base n=low F%2^base n := by
    unfold X prefixAt low
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show base n≤F.h 0+1 by unfold base;omega)),Nat.mod_mod]
  have g := (inherit e).2.1
  have j := IslandPortOddFloor.mono (x:=X F 0) q
  rw [g] at j
  unfold base at *
  omega

theorem limit {n : ℕ} (a : 5000≤n) {F : Data n} (d : Ok F) :
    8*score (base n) (low F) (base n) ≤ 7*base n+8 := by
  have u := work a d
  have b := budget (base n) (low F) (base n) le_rfl
  have := IslandPortOddFloor.mono (x:=low F) (Nat.le_succ (base n))
  rw [odds] at b
  split at b <;> omega

theorem slack {n : ℕ} (a : 5000≤n) {F : Data n} (d : Ok F) :
    score (base n) (low F) (base n)+97*height n/100+base n/40≤base n := by
  have m := limit a d
  have b := Nat.pow_le_pow_left (show 5000≤n+1 by omega) 6
  unfold height base at *
  omega
#print axioms slack
#print axioms work
end
end IslandPortRatioLimit
