-- Lean 4.30.0-rc2. Covers only of edges actually realised by opposite colours.
import Mathlib.Data.Nat.Sqrt
import IslandPortJoint
import StripTower
namespace IslandPortTower
open IslandLadder IslandLadderLog IslandPortCharge IslandPortJoint GuardRunStack
open OrbitWindows CrossScale GateTest Filter PrimitiveRoots WordCover Classical
noncomputable section

def src (h x : ℕ) := (2^h≤x ∧ Boundary x) ∧ ¬PortPair.exceptional h x
def depth (h : ℕ) := h-8*step h
def root (h : ℕ) := (depth h+step h).sqrt
def Ready (h : ℕ) := 8*step h≤h ∧ 6*h≤2^step h

set_option maxRecDepth 16384 in
theorem ready : ∀ᶠ h : ℕ in atTop, Ready h := by
  filter_upwards [eventually_ge_atTop (2^64)] with h l
  have m : 64≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 64≤n) : 8*(32768*(n+1))≤2^n := by
    induction n,e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];linarith only [ih, Nat.zero_le n]
  refine ⟨(u _ m).trans (Nat.log2_self_le (by omega)),?_⟩
  have a := Nat.lt_log2_self (n:=h)
  have b := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3+(h.log2+1)≤step h by unfold step;omega)
  rw [pow_add] at b
  omega

def RealEdge (h y z : ℕ) := ∃ x<2*2^h, src h x ∧
  Pair h (step h) (depth h) ((root h)^2) x y z

structure Cover (h : ℕ) where
  Y : Finset ℕ
  Z : Finset ℕ
  w : ℕ → ℝ
  u : ℕ → ℝ
  pos : ∀ i, 0≤w i
  nonneg : ∀ i, 0≤u i
  hit : ∀ y z, RealEdge h y z → (0<w y → y∈Y) ∧ (0<u z → z∈Z) ∧ 1≤w y+u z

def mass {h : ℕ} (c : Cover h) := (∑ y ∈ c.Y, c.w y)+(∑ z ∈ c.Z, c.u z)
def cost {h : ℕ} (c : Cover h) :=
  (budget (step h) (depth h) ((root h)^2):ℝ)*(6*h+1:ℝ)*mass c / 2^h

theorem row {h : ℕ} (a : Ready h) (c : Cover h) : rate src h ≤ cost c := by
  have l : depth h+8*step h≤h := by unfold depth;have := a.1;omega
  have p : 0<step h := by unfold step;positivity
  have v : root h^2≤depth h+step h := by rw [pow_two];exact Nat.sqrt_le _
  unfold rate cost mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply weighted (by omega) p a.2 v _ _ _ _ c.pos c.nonneg
  intro x u g
  obtain ⟨y,z,r⟩ := pair ((root h)^2) l p
    (x:=x) (fun w => g.2 (.inl w)) (fun w => g.2 (.inr w)) g.1.2
  exact ⟨y,z,r,c.hit y z ⟨x,u,g,r⟩⟩

theorem split (h : ℕ) : LeakSeries.term h ≤ rate PortPair.exceptional h + rate src h := by
  unfold LeakSeries.term OrbitPower.shell rate src
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (GuardRunPack.split _ _ _)) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ h in atTop, ∀ c : ∀ i, Cover i,
      ε ≤ ∑ i ∈ Finset.Ico (h+1) (StripTower.last h+1), cost (c i) := by
  obtain ⟨δ,p,g⟩ := StripTower.forced bad
  obtain ⟨N,f⟩ := eventually_atTop.mp ready
  have tail := (tendsto_sum_nat_add (rate PortPair.exceptional)).eventually
    (gt_mem_nhds (show (0:ℝ)<δ/2 by linarith))
  obtain ⟨K,b⟩ := eventually_atTop.mp tail
  refine ⟨δ/2,by linarith,?_⟩
  filter_upwards [g,eventually_ge_atTop N,eventually_ge_atTop K] with h v l m
  intro c
  let I := Finset.Ico (h+1) (StripTower.last h+1)
  have s : StripTower.portion h=∑ i ∈ I, LeakSeries.term i := by
    unfold StripTower.portion StripTower.count I
    rw [Finset.sum_Ico_eq_sub _ (by have := StripTower.inc h;omega)]
  have a : (∑ i ∈ I, LeakSeries.term i)≤
      ∑ i ∈ I, (rate PortPair.exceptional i+cost (c i)) := by
    apply Finset.sum_le_sum
    intro i u
    have := Finset.mem_Ico.mp u
    exact (split i).trans (add_le_add le_rfl (row (f i (by omega)) _))
  rw [Finset.sum_add_distrib] at a
  have r : (∑ i ∈ I, rate PortPair.exceptional i)<δ/2 := by
    unfold I
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm (h+1)]
    exact lt_of_le_of_lt (((summable_nat_add_iff (h+1)).mpr PortPair.paid).sum_le_tsum _
      (fun _ _ => by unfold rate;positivity)) (b _ (by omega))
  rw [s] at v
  change δ/2≤∑ i ∈ I, cost (c i)
  linarith
#print axioms forced
end
end IslandPortTower
