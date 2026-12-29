-- Lean 4.30.0-rc2. Every smaller dyadic first entry is normal, on one set of initial endpoints.
import IslandPortRatioRelayFiber
namespace IslandPortRatioRelayMask
open ForestGateFamily Finset Classical CrossScale Clock24 FloorVisits StripNearTest
open IslandPortRatioRelayFiber IslandPortRatioFutureTail GuardClockTail
noncomputable section
variable {n b z : ℕ}
def fee (n : ℕ) := 4*steps (height n)^3*(height n+1)*IslandPortRatioFutureCost.price n
def level (n : ℕ) := 4*(height n+1)*fee n
def clean (n b z : ℕ) := ∀ t≤b,|dev z t|≤radius t (level n)
def mask (n b : ℕ) := (Icc (2^(b-1)) (2^b)) ∩ (range (b+1)).biUnion
  fun t => bad (b+1) t (level n)
theorem test (u : z∈Icc (2^(b-1)) (2^b)) (e : ¬clean n b z) : z∈mask n b := by
  unfold clean at e
  push Not at e
  obtain ⟨t,c,d⟩ := e
  refine mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le c),
    mem_filter.mpr ⟨mem_range.mpr ?_,d⟩⟩⟩
  exact (mem_Icc.mp u).2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
theorem small (l : b≤height n) : (mask n b).card*fee n≤2^b := by
  let F := fun t => bad (b+1) t (level n)
  have p : 0<level n := by
    unfold level fee steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks;positivity
  have d : (mask n b).card≤∑ t∈range (b+1),(F t).card :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  have c := Nat.mul_le_mul_right (level n) d
  rw [sum_mul] at c
  have m := c.trans (sum_le_sum (fun t T => IslandPortRatioFutureTail.cost (b+1) t
    (level n) (mem_range.mp T).le p))
  rw [sum_const,nsmul_eq_mul,card_range,pow_succ] at m
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*(height n+1) by positivity)
  unfold level at m
  linarith only [m,Nat.mul_le_mul_right (2^b) l]
def stage (n b : ℕ) :=
  (mask n b ×ˢ (range (steps (height n)) ×ˢ range (steps (height n)))).biUnion fun w =>
    fiber b (height n) 0 w.1 w.2.1 w.2.2
def blocked (n : ℕ) := shell n ∩ (range (height n+1)).biUnion (stage n)
theorem cost (n : ℕ) : (blocked n).card*IslandPortRatioFutureCost.price n≤2^height n := by
  let B := height n
  let P := IslandPortRatioFutureCost.price n
  have one (b) (l : b≤B) : (stage n b).card*P*(B+1) ≤ 2^B := by
    have w : (stage n b).card≤(mask n b).card*(steps B*steps B)*widthE b B := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (widthE b B) (fun z Z =>
        IslandPortRatioRelayFiber.count l (mem_Icc.mp (mem_inter.mp (mem_product.mp Z).1).1).1
          (mem_range.mp (mem_product.mp (mem_product.mp Z).2).1) z.2.2)).trans
      simp [smul_eq_mul,mask,B]
    have d := small (n:=n) l
    change (mask n b).card*(4*steps B^3*(B+1)*P)≤2^b at d
    have e : 2^b*2^(B+2-b)=2^B*4 := by
      rw [show 4=2^2 by decide,←pow_add,←pow_add];congr 1;omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w)).trans
    unfold widthE
    linarith only [Nat.mul_le_mul_right (2^(B+2-b)) d,e]
  have j : (blocked n).card≤∑ b∈range (B+1),(stage n b).card :=
    (card_le_card inter_subset_right).trans card_biUnion_le
  have d := Nat.mul_le_mul_right (B+1) (Nat.mul_le_mul_right P j)
  rw [sum_mul,sum_mul] at d
  have w := d.trans (sum_le_sum (fun b H => one b (Nat.le_of_lt_succ (mem_range.mp H))))
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_id,mul_comm (B+1)] at w
  exact Nat.le_of_mul_le_mul_right w (Nat.succ_pos _)
#print axioms cost
end
end IslandPortRatioRelayMask
