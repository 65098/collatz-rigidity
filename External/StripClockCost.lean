-- Lean 4.30.0-rc2. PortMatching and IslandPortTower from the joint cache.
import StripNarrow
import PortMatching
namespace StripClockCost
open StripClock StripNoise IslandPortTower IslandLadderLog IslandPortCharge
open PrimitiveRoots GuardRunStack WordCover GateTest Filter PortMatching
noncomputable section

-- The shift estimate follows IslandLadderPort.shiftPaid, applied to noise.
theorem shiftPaid : Summable (rate (fun h x => noise h (x+1))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    (StripNoise.paid.add (summable_geometric_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)))
  intro h
  have c (n : ℕ) : tally (fun x => noise h (x+1)) n ≤ tally (noise h) (n+1) := by
    unfold tally
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [OddCharge.bill,OddCharge.bill.eq_2 _ (n+1)]
      exact Nat.add_le_add_right ih _
  have e : tally (fun x => noise h (x+1)) (2*2^h)≤tally (noise h) (2*2^h)+1 := by
    apply (c _).trans
    unfold tally;rw [OddCharge.bill]
    apply Nat.add_le_add_left
    unfold bit;split <;> omega
  unfold rate
  rw [div_pow,one_pow,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast e

def faults (h x : ℕ) := noise h x ∨ noise h (x+1)
def keep (h x : ℕ) := src h x ∧ ¬faults h x
def loss (h : ℕ) := rate PortPair.exceptional h + rate noise h +
    rate (fun j i => noise j (i+1)) h

theorem lossPaid : Summable loss :=
  (PortPair.paid.add StripNoise.paid).add shiftPaid

theorem partition (h : ℕ) : LeakSeries.term h ≤ loss h + rate keep h := by
  apply (IslandPortTower.split h).trans
  unfold loss
  rw [add_assoc,add_assoc]
  apply add_le_add le_rfl
  unfold rate;rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have q : tally (faults h) (2*2^h) ≤ tally (noise h) (2*2^h)+
      tally (fun i => noise h (i+1)) (2*2^h) := by
    apply (GuardRunPack.split (faults h) (noise h) _).trans
    apply Nat.add_le_add_left
    unfold tally;apply HubVariance.mono
    intro x _
    by_cases b : faults h x ∧ ¬noise h x
    · have := b.1.resolve_left b.2
      simp [bit,b,this]
    simp [bit,b]
  rw [← add_assoc]
  exact (GuardRunPack.split (src h) (faults h) _).trans (Nat.add_le_add_right q _)

def fee (h : ℕ) (m : ℝ) := (6*step h+2:ℝ)*(span h:ℝ)*m / (2:ℝ)^(7*step h) / root h

theorem invoice {h : ℕ} (a : Ready h) (c : Cover h) :
    (tally (keep h) (2*2^h):ℝ) ≤
      (budget (step h) (depth h) (root h ^ 2):ℝ)*(span h:ℝ)*mass c := by
  have l : depth h+8*step h≤h := by unfold depth;have := a.1;omega
  have p : 0<step h := by unfold step;positivity
  have v : root h^2≤depth h+step h := by rw [pow_two];exact Nat.sqrt_le _
  unfold mass
  apply StripNarrow.weighted l p a.2 v _ _ _ _ c.pos c.nonneg
  intro x u g
  obtain ⟨y,z,r⟩ := IslandPortJoint.pair ((root h)^2) l p
    (x:=x) (fun w => g.1.2 (.inl w)) (fun w => g.1.2 (.inr w)) g.1.1.2
  exact ⟨fun w => g.2 (.inl w),fun w => g.2 (.inr w),y,z,r,c.hit y z ⟨x,u,g.1,r⟩⟩

theorem priced : ∃ C : ℝ, 0<C ∧ ∀ h, Ready h → ∀ c : Cover h,
    rate keep h ≤ C*fee h (mass c) := by
  obtain ⟨C,p,w⟩ := IslandPortCharge.price
  refine ⟨C+1,by linarith,fun h a c => ?_⟩
  have t : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have j : 1≤root h := Nat.sqrt_le_sqrt (by omega : 1≤depth h+step h)
  have l : root h^2≤depth h+step h := Nat.sqrt_le' _
  have r : (0:ℝ)<root h := by exact_mod_cast j
  have m : 0≤mass c := add_nonneg (Finset.sum_nonneg (fun i _ => c.pos i))
    (Finset.sum_nonneg (fun i _ => c.nonneg i))
  have q := mul_le_mul_of_nonneg_left (invoice a c) r.le
  have n := mul_le_mul_of_nonneg_right (w _ _ _ j l)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span h)) m)
  have g : (2:ℝ)^h=2^(depth h+step h)*2^(7*step h) := by
    rw [← pow_add];congr 1;unfold depth;have := a.1;omega
  unfold rate fee
  apply le_trans (b:=C*((6*step h+2:ℝ)*(span h:ℝ)*mass c / (2:ℝ)^(7*step h) / root h))
  · rw [g]
    field_simp
    linarith only [q,n]
  exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) m)
      (pow_nonneg (by norm_num) _)) r.le)

def band (H : ℕ) := Finset.Ico (H+1) (StripTower.last H+1)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ H in atTop, ∀ c : ∀ h, Cover h,
      ε ≤ ∑ h ∈ band H, fee h (mass (c h)) := by
  obtain ⟨C,p,w⟩ := priced
  obtain ⟨δ,u,b⟩ := StripTower.forced bad
  obtain ⟨N,f⟩ := eventually_atTop.mp ready
  obtain ⟨K,z⟩ := eventually_atTop.mp ((tendsto_sum_nat_add loss).eventually
    (gt_mem_nhds (show (0:ℝ)<δ/2 by linarith)))
  refine ⟨δ/2/C,by positivity,?_⟩
  filter_upwards [b,eventually_ge_atTop N,eventually_ge_atTop K] with H a l j c
  have e : StripTower.portion H=∑ h ∈ band H, LeakSeries.term h := by
    unfold StripTower.portion StripTower.count band
    rw [Finset.sum_Ico_eq_sub _ (by have := StripTower.inc H;omega)]
  have t : (∑ i ∈ band H, LeakSeries.term i)≤
      ∑ i ∈ band H, (loss i+C*fee i (mass (c i))) := by
    apply Finset.sum_le_sum
    intro i m
    have := Finset.mem_Ico.mp m
    exact (partition i).trans (add_le_add le_rfl (w i (f i (by omega)) _))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at t
  have s : (∑ i ∈ band H, loss i)<δ/2 := by
    unfold band
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm (H+1)]
    exact lt_of_le_of_lt (((summable_nat_add_iff (H+1)).mpr lossPaid).sum_le_tsum _
      (fun _ _ => by unfold loss rate;positivity)) (z _ (by omega))
  rw [div_le_iff₀ p]
  linarith

theorem matching (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ S : ℕ → Finset (ℕ × ℕ), (∀ h, Matching h (S h)) ∧
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ H in atTop, ε ≤ ∑ h ∈ band H, fee h (2*((S h).card:ℝ)) := by
  choose S hs hc using existsMatching
  choose c v using hc
  obtain ⟨ε,p,g⟩ := forced bad
  refine ⟨S,hs,ε,p,?_⟩
  filter_upwards [g] with H w
  apply (w c).trans
  apply Finset.sum_le_sum
  intro h _
  unfold fee
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (v h) (by positivity))
      (by positivity)) (by positivity)

#print axioms lossPaid
#print axioms priced
#print axioms forced
#print axioms matching
end
end StripClockCost
