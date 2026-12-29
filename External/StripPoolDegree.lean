-- Lean 4.30.0-rc2. One common budget across all later batches of the early table.
import StripPoolDiv
namespace StripPoolDegree
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
noncomputable section
variable {n a y O T w H : ℕ} {f : ℕ → Sample n} {U W : Finset ℕ} {r : ℕ → MapRow}
def coord (f : ℕ → Sample n) (a : ℕ) (r : ℕ → MapRow) (i : Arm n) (x : ℕ) :=
  value (F f a) i.1 i.2 (r x).first
def Changes (f : ℕ → Sample n) (a : ℕ) (r : ℕ → MapRow) (x y : ℕ) (i : Arm n) :=
  StripPoolCross.change (F f a) (F f (r x).batch) (F f (r y).batch)
    (r x).first (r y).first (r x).last (r y).last i.1 i.2

theorem inject (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (i : Arm n) : Set.InjOn (coord f a r i) ↑W := by
  intro x hx y hy he
  have l := (e x hx).2.2.1
  have q := (e y hy).2.2.1
  have g := p.1.2.2.2.2.2.2.1 _ p.2.2
  have eq : (r x).first=(r y).first := by
    rcases i with ⟨j,b⟩
    have m := ForestCoreSync.matching g.1.1.1.1.1.1.1.1 j j
    cases b
    · exact m.1 (mem_erase.mp l.1).2 (mem_erase.mp q.1).2 he
    exact m.2 (mem_erase.mp l.1).2 (mem_erase.mp q.1).2 he
  exact l.2.1.symm.trans ((congrArg (fun z => word (atRow (F f a) z)) eq).trans q.2.1)

def Budget (f : ℕ → Sample n) (a : ℕ) (W : Finset ℕ) (r : ℕ → MapRow) :=
  ∀ y∈W, ∀ {O T w},3*w≤precision n → ∀ {i j z : Arm n},
    Box (F f a) O T w i → Box (F f a) O T w j → Box (F f a) O T w z →
    ∀ {A : Finset ℕ}, A⊆W → y∉A →
      (∀ x∈A, ∀ u∈({i,j,z} : Finset (Arm n)), Changes f a r x y u) →
      ∀ H : ℕ, (∀ x∈insert y A, ∀ q∈insert y A,coord f a r i x≤coord f a r i q+H) →
        A.card≤H/fee (F f a) i j z
theorem degree (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (d : ∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f a (r x) (r y)) : Budget f a W r := by
  intro y v O T w l i j z b s t A h ne m H small
  let V := fun x => (coord f a r i x:ℤ)
  have pos : 0<fee (F f a) i j z := by unfold fee StripTriStamp.radix;positivity
  have sub : insert y A ⊆ W := insert_subset v h
  have H0 := ForestJumpFiber.cap (insert y A) V (V y) (H:=H) pos
  rw [card_insert_of_notMem ne] at H0
  apply Nat.le_of_succ_le_succ
  apply H0
  · intro x m0
    rcases mem_insert.mp m0 with rfl|u
    · simp
    exact StripPoolDiv.multiple p (e x (h u)).2.2.1.1 (e y v).2.2.1.1 (d x (h u) y v).2.2.1 l b s t
      (m x u i (by simp)) (m x u j (by simp)) (m x u z (by simp))
  intro x X q Z N
  have n0 : coord f a r i x≠coord f a r i q := fun eq => N (inject p e i (sub X) (sub Z) eq)
  have := small x X q Z
  have := small q Z x X
  unfold V
  rw [abs_le]
  omega
#print axioms inject
#print axioms degree
end
end StripPoolDegree
