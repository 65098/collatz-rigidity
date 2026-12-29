-- Lean 4.30.0-rc2. Joint cost even with neighbor-specific paths of jumps.
import StripPoolWalk
namespace StripPoolBound
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
noncomputable section
variable {n a y O T w H : ℕ} {f : ℕ → Sample n} {U W : Finset ℕ} {r : ℕ → MapRow}
open StripPoolDegree StripPoolWalk StripPreSpan StripPoolToll
def Cost (f : ℕ → Sample n) (a : ℕ) (W : Finset ℕ) (r : ℕ → MapRow) :=
  ∀ y∈W, ∀ i j z : Arm n, ∀ A : Finset ℕ, A⊆W → y∉A →
    (∀ x∈A, Path f a r x y i j ∧ Path f a r x y i z) →
    ∀ H : ℕ, (∀ x∈insert y A, ∀ q∈insert y A,coord f a r i x≤coord f a r i q+H) →
    let D := fee (F f a) i j z
    let batches := ((insert y A).image (fun x => (r x).batch)).card
    A.card*D + (batches-1)*(tol n-D) ≤ H

theorem cost (p : real (F f a)) (e : ∀ x∈W,DataAt f a U x (r x))
    (d : ∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f a (r x) (r y)) : Cost f a W r := by
  intro y v i j z A h ne m H small
  let D := fee (F f a) i j z
  let V := coord f a r i
  let b := fun x => (r x).batch
  have pos : 0<D := by unfold D fee StripTriStamp.radix;positivity
  have sub : insert y A ⊆ W := insert_subset v h
  have div (x) (X : x∈insert y A) : (D:ℤ) ∣ (V x:ℤ)-V y := by
    rcases mem_insert.mp X with rfl|u
    · simp
    exact StripPoolWalk.multiple p e (d x (h u) y v) (h u) v (m x u).1 (m x u).2
  have pack0 : charge (insert y A) b D (tol n) ≤ H := by
    refine StripPoolToll.pack (v:=V) _ ?_ small
    intro x X q Q N le
    have ns : V x ≠ V q := fun eq => N (inject p e i (sub X) (sub Q) eq)
    have t := dvd_sub (div q Q) (div x X)
    rw [sub_sub_sub_cancel_right] at t
    have l := Int.le_of_dvd (by omega : (0:ℤ)<(V q:ℤ)-V x) t
    refine ⟨by omega,?_⟩
    intro neq
    have ap := ((d x (sub X) q (sub Q)).2.2.2 neq i.1 i.2 i.1 i.2).1
    change ¬StripFuzzySpan.Around (V x) (V q) (tol n-1) at ap
    unfold StripFuzzySpan.Around at ap
    omega
  rw [charge,card_insert_of_notMem ne,Nat.add_sub_cancel] at pack0
  exact pack0

def Spread (f : ℕ → Sample n) (a : ℕ) (W : Finset ℕ) (r : ℕ → MapRow) :=
  ∀ i : Arm n,∀ x∈W,∀ y∈W,coord f a r i x≤coord f a r i y+(2^(height n-1)-1)
theorem spread (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : U⊆range (count n)) (e : ∀ x∈W,DataAt f a U x (r x)) : Spread f a W r := by
  intro i x X y Y
  have shell (z) (hz : z∈W) : coord f a r i z ∈ StripNearTest.shell n :=
    StripPoolSample.inside a0 (o.1 (r z).batch (mem_range.mp (s (e z hz).1))).1
      ((e z hz).2.2.1.2.2.2 i.1 i.2)
  have q := (mem_Ioc.mp (shell x X)).2
  have t := (mem_Ioc.mp (shell y Y)).1
  have z := (StripPoolRates.room a0).1
  have g : 2^height n=2^(height n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤height n)]
  omega

theorem globalCap (k : Cost f a W r) (g : Spread f a W r)
    (v : y∈W) {i j z : Arm n} {A : Finset ℕ} (h : A⊆W) (ne : y∉A)
    (m : ∀ x∈A, Path f a r x y i j ∧ Path f a r x y i z) :
    A.card*fee (F f a) i j z < 2^(height n-1) := by
  have sub : insert y A ⊆ W := insert_subset v h
  have q := k y v i j z A h ne m _ (fun x X t Z => g i x (sub X) t (sub Z))
  dsimp only at q
  have z := Nat.two_pow_pos (height n-1)
  omega
#print axioms cost
#print axioms spread
#print axioms globalCap
end
end StripPoolBound
