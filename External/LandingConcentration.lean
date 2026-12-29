import LandingSpan

namespace LandingConcentration
open Finset Classical CrossScale Clock24 FloorVisits IslandPortRatioRelayFiber
open DensityLanding DensityDescent DensityFast PortResidualBand LandingBudget
open LandingWidth LandingAverage LandingLinear LandingSupport LandingSpan PortResidualMask
noncomputable section
variable {s b d H : ℕ}

/-- Only sites realized by a regular, retained endpoint at this height. -/
def sites (d H s b : ℕ) := (unresolved b H).filter fun z =>
  ∃ y ∈ kept d H s b 88, y ∉ blocked (bits s) ∧
    ∃ t < steps (bits s), Landing (2^b) y z t

theorem row (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) (u : b ∈ levels s) :
    (kept d H s b 88).card ≤ (blocked (bits s)).card +
      (sites d H s b).card * span s * 2 * (529*3^s) / 2^b := by
  obtain ⟨l,h⟩ := mem_Icc.mp u
  let J := (sites d H s b ×ˢ times s b) ×ˢ range 2
  let G := fun w : (ℕ × ℕ) × ℕ => bin s b w.1.1 w.1.2 w.2 88
  have sub : kept d H s b 88 ⊆ blocked (bits s) ∪ J.biUnion G := by
    intro y Y
    by_cases e : y ∈ blocked (bits s)
    · exact mem_union_left _ e
    apply mem_union_right
    obtain ⟨p,c⟩ := mem_filter.mp Y
    obtain ⟨t,T,z,Z,v⟩ := landing p ((margin a).trans l) h big
    have R := (limits (mem_sdiff.mp p).1).2.1
    have k : t ∈ times s b := mem_filter.mpr ⟨mem_range.mpr T,y,R,e,z,
      (mem_Icc.mp (mem_filter.mp Z).1).1,v⟩
    exact mem_biUnion.mpr ⟨((z,t),odds y t % 2),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨Z,y,Y,e,t,T,v⟩,k⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr R,v,rfl⟩,c⟩⟩
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^b)).mpr
  apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
  have size : J.card ≤ (sites d H s b).card * span s * 2 := by
    simp only [J,card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bounded a u))
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  rw [sum_mul,←smul_eq_mul J.card,←sum_const]
  apply sum_le_sum
  intro w W
  obtain ⟨z,t⟩ := mem_product.mp (mem_product.mp W).1
  have v := (mem_Icc.mp (mem_filter.mp (mem_filter.mp z).1).1).1
  have q := mem_range.mp (mem_filter.mp t).1
  have m := wide a l
  exact LandingWidth.width h v q (by omega) _ 88

def meanMiss (d H s : ℕ) : ℝ := (∑ b ∈ levels s, ((sites d H s b).card:ℝ) / 2^b) / (levels s).card

theorem total (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) :
    (fast d H s).card ≤ 2*(blocked (bits s)).card +
      (2116:ℝ)*span s*3^s*meanMiss d H s := by
  have p : 0 < (levels s).card := card_pos.mpr ⟨s,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have room : 4*steps (bits s) ≤ 88*(levels s).card := by
    unfold levels
    rw [Nat.card_Icc]
    have := clocks a
    omega
  have one (b) (u : b ∈ levels s) :
      ((kept d H s b 88).card:ℝ) ≤ ((blocked (bits s)).card:ℝ) +
        1058 * span s * 3^s * (((sites d H s b).card:ℝ) / 2^b) := by
    have r := row (d:=d) a big u
    apply le_trans (Nat.cast_le.mpr r)
    rw [Nat.cast_add]
    apply add_le_add_right
    apply (Nat.cast_div_le ..).trans
    push_cast
    exact le_of_eq (by ring)
  have r : ((fast d H s).card:ℝ) * (levels s).card ≤
      2*∑ b ∈ levels s, ((kept d H s b 88).card:ℝ) := by
    exact_mod_cast (cover (d:=d) (H:=H) (by decide : 0 < 88) room)
  have c := r.trans (mul_le_mul_of_nonneg_left (sum_le_sum one) (by norm_num))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at c
  unfold meanMiss
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (levels s).card by positivity)
  rw [add_mul, mul_assoc _ (_ / _),div_mul_cancel₀ _ (by positivity)]
  linarith only [c]

theorem tail (s : ℕ) :
    (blocked (bits s)).card * (s+1)^4 ≤ 6*3^s := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (width s).2.2) 4)).trans
    ((PortResidualMask.cost _).trans (width s).2.1)

theorem normalized (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) :
    ((fast d H s).card:ℝ) / 3^s ≤ 12 / ((s:ℝ)+1)^4 +
      2116*span s*meanMiss d H s := by
  have j : ((blocked (bits s)).card:ℝ) * ((s:ℝ)+1)^4 ≤ 6*3^s := by exact_mod_cast tail s
  have q : 2*((blocked (bits s)).card:ℝ) ≤ 12 / ((s:ℝ)+1)^4 * 3^s := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [j]
  rw [div_le_iff₀ (by positivity)]
  linarith only [q,total (d:=d) a big]
#print axioms normalized
end
end LandingConcentration
