-- Lean 4.30.0-rc2. One arbitrary post-selection rank interval per arm, projected over all tables.
import IslandPortRatioQuietRange
namespace IslandPortRatioQuietRankGame
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical IslandPortRatioQuietRank IslandPortRatioQuietRange
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
  {x y m q : ℕ} {i : Arm n}
structure ListAt (n : ℕ) where
  arm : Arm n
  lo : ℕ
  hi : ℕ
def hits (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (d : ListAt n) :=
  band f r E W d.arm d.lo d.hi
def price (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (d : ListAt n) :=
  (d.hi-d.lo) + 2*((hits f r E W d).sup fun x => (block f r E W d.arm x).card-1)
theorem count (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (d : ListAt n) : (hits f r E W d).card≤price f r E W d := by
  rcases (hits f r E W d).eq_empty_or_nonempty with h|e
  · rw [h,card_empty];omega
  obtain ⟨x,X,y,Y,u⟩ := ends a p g M d.arm d.lo d.hi e
  have s := le_sup (f:=fun t => (block f r E W d.arm t).card-1) X
  have t := le_sup (f:=fun t => (block f r E W d.arm t).card-1) Y
  unfold price hits
  dsimp only at s t
  omega
def banned (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (D : Finset (ListAt n)) :=
  D.biUnion (hits f r E W)
theorem avoid (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) {A B : Finset ℕ} (L R : ℕ → Finset (ListAt n)) {K : ℕ}
    (l : ∀ x∈A, ∑ d∈L x,price f r E W d≤K)
    (h : ∀ y∈B, ∑ d∈R y,price f r E W d≤K)
    (s : ℕ) (u : B.card+2*s≤2*A.card) :
    ∃ U⊆A,∃ V⊆B,U.card=s ∧ B.card≤V.card+s*(3*K) ∧
      ∀ x∈U,∀ y∈V,y∉banned f r E W (L x) ∧ x∉banned f r E W (R y) := by
  have b (D : Finset (ListAt n)) : (banned f r E W D).card≤∑ d∈D,price f r E W d :=
    card_biUnion_le.trans (sum_le_sum fun d _ => count a p g M d)
  exact IslandPortRatioQuietBlock.rect (fun x X => (b _).trans (l x X))
    (fun y Y => (b _).trans (h y Y)) s u
#print axioms avoid
end
end IslandPortRatioQuietRankGame
