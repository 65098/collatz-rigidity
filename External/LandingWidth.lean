import LandingBudget

namespace LandingWidth
open Finset Classical FloorVisits Clock24 CrossScale IslandPortRatioRelayFiber
open DensityLanding DensityDescent DensityFast PortResidualBand LandingBudget
noncomputable section
variable {s b z t K d H : ℕ}

def bin (s b z t i K : ℕ) := (group s b z t i).filter
  fun y => spent y (steps (bits s)) b ≤ K

theorem width (hi : b ≤ s) (u : 2^(b-1) ≤ z)
    (w : t < steps (bits s)) (h : 2*t ≤ z) (i K : ℕ) :
    (bin s b z t i K).card * 2^b ≤ (6*K+1)*3^s := by
  let A := bin s b z t i K
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card * _ ≤ _
    simp [e]
  let x := A.min' v
  let y := A.max' v
  obtain ⟨p,c⟩ := mem_filter.mp (show x∈bin s b z t i K from min'_mem A v)
  obtain ⟨q,_⟩ := mem_filter.mp (show y∈bin s b z t i K from max'_mem A v)
  obtain ⟨a,l,j⟩ := mem_filter.mp p
  obtain ⟨g,r,k⟩ := mem_filter.mp q
  have f := narrow (mem_Ico.mp a) (mem_Ico.mp g) l r h
  have m := narrow (mem_Ico.mp g) (mem_Ico.mp a) r l h
  have eq : odds y t = odds x t := by omega
  have line1 := LandingBudget.line l w.le c
  have line2 := (GuardPackSpace.line r eq).1
  have dist : z*y ≤ z*x + K*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right y line1,Nat.mul_le_mul_right x line2]
  have sub : A ⊆ Icc x y := fun _ a => mem_Icc.mpr ⟨min'_le _ _ a,le_max' _ _ a⟩
  have count := card_le_card sub
  rw [Nat.card_Icc] at count
  have xy : x ≤ y := min'_le _ _ (max'_mem A v)
  have dz : 2^b ≤ 2*z := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at e
    omega
  have sy : y ≤ 3^s*3 := by rw [←pow_succ]; exact (mem_Ico.mp g).2.le
  have sb : 2^b ≤ 3^s :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (Nat.pow_le_pow_left (by decide) _)
  apply le_trans (Nat.mul_le_mul_right (2^b) (show A.card ≤ y-x+1 by omega))
  have a1 := Nat.mul_le_mul_left (y-x) dz
  have a2 := Nat.mul_le_mul_left K sy
  have d1 := congrArg (fun j => z*j) (Nat.sub_add_cancel xy)
  dsimp at d1
  linarith only [dist,a1,a2,d1,sb]

def kept (d H s b K : ℕ) := (fast d H s).filter
  fun y => spent y (steps (bits s)) b ≤ K

theorem price (lo : PortResidualDrop.stop (bits s) ≤ b) (hi : b ≤ s)
    (big : 2^(6*bits s) ≤ H) (wide : 2*steps (bits s) ≤ 2^(b-1)) :
    (kept d H s b K).card * 2^b ≤
      (unresolved b H).card * (steps (bits s)*2) * ((6*K+1)*3^s) := by
  let J := unresolved b H ×ˢ (range (steps (bits s)) ×ˢ range 2)
  let G := fun w : ℕ × ℕ × ℕ => bin s b w.1 w.2.1 w.2.2 K
  have sub : kept d H s b K ⊆ J.biUnion G := by
    intro y Y
    obtain ⟨p,c⟩ := mem_filter.mp Y
    obtain ⟨t,T,z,Z,l⟩ := landing p lo hi big
    exact mem_biUnion.mpr ⟨(z,t,odds y t % 2),mem_product.mpr ⟨Z,mem_product.mpr
      ⟨mem_range.mpr T,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (limits (mem_sdiff.mp p).1).2.1,l,rfl⟩,c⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul,show (unresolved b H).card * (steps (bits s)*2) = J.card by simp [J],
      ←smul_eq_mul J.card,←sum_const]
  apply sum_le_sum
  intro w W
  obtain ⟨a,v⟩ := mem_product.mp W
  have h := (mem_Icc.mp (mem_filter.mp a).1).1
  have t := mem_range.mp (mem_product.mp v).1
  exact width hi h t (by omega) _ _
#print axioms price
end
end LandingWidth
