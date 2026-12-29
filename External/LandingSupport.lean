import LandingLinear

namespace LandingSupport
open Finset Classical FloorVisits Clock24 CrossScale IslandPortRatioRelayFiber
open DensityLanding DensityDescent DensityFast PortResidualBand LandingBudget
open LandingWidth LandingAverage LandingLinear
noncomputable section
variable {s b d H : ℕ}

def levels (s : ℕ) := Icc (s/2) s

/-- Each pair is paid only once, even if reached from many endpoints. -/
def pairs (d H s b : ℕ) :=
  (unresolved b H ×ˢ range (steps (bits s))).filter fun p =>
    ∃ y ∈ kept d H s b 88, Landing (2^b) y p.1 p.2

def mean (d H s : ℕ) : ℝ :=
  (∑ b ∈ levels s, ((pairs d H s b).card:ℝ) / 2^b) / (levels s).card

theorem price (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) (u : b ∈ levels s) :
    (kept d H s b 88).card * 2^b ≤
      (pairs d H s b).card * 2 * (529*3^s) := by
  obtain ⟨l,h⟩ := mem_Icc.mp u
  let J := pairs d H s b ×ˢ range 2
  let G := fun w : (ℕ × ℕ) × ℕ => bin s b w.1.1 w.1.2 w.2 88
  have sub : kept d H s b 88 ⊆ J.biUnion G := by
    intro y Y
    obtain ⟨p,c⟩ := mem_filter.mp Y
    obtain ⟨t,T,z,Z,v⟩ := landing p ((margin a).trans l) h big
    have k : (z,t) ∈ pairs d H s b :=
      mem_filter.mpr ⟨mem_product.mpr ⟨Z,mem_range.mpr T⟩,y,Y,v⟩
    exact mem_biUnion.mpr ⟨((z,t),odds y t % 2),mem_product.mpr
      ⟨k,mem_range.mpr (Nat.mod_lt _ (by decide))⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (limits (mem_sdiff.mp p).1).2.1,v,rfl⟩,c⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul,show (pairs d H s b).card * 2 = J.card by simp [J],
      ←smul_eq_mul J.card,←sum_const]
  apply sum_le_sum
  intro w W
  obtain ⟨z,t⟩ := mem_product.mp (mem_filter.mp (mem_product.mp W).1).1
  have v := (mem_Icc.mp (mem_filter.mp z).1).1
  have q := mem_range.mp t
  have m := wide a l
  exact LandingWidth.width h v q (by omega) _ 88

theorem control (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) :
    ((fast d H s).card:ℝ) / 3^s ≤ 2116 * mean d H s := by
  have p : 0 < (levels s).card := card_pos.mpr ⟨s,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have room : 4*steps (bits s) ≤ 88*(levels s).card := by
    unfold levels
    rw [Nat.card_Icc]
    have := clocks a
    omega
  have one (b) (u : b ∈ levels s) :
      ((kept d H s b 88).card:ℝ) ≤ (2*(529*(3:ℝ)^s)) * (((pairs d H s b).card:ℝ)/2^b) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mpr
    rw [mul_comm _ ((pairs d H s b).card:ℝ),←mul_assoc]
    exact_mod_cast (price (d:=d) a big u)
  have r : ((fast d H s).card:ℝ) * (levels s).card ≤
      2*∑ b ∈ levels s, ((kept d H s b 88).card:ℝ) := by
    exact_mod_cast (cover (d:=d) (H:=H) (by decide : 0 < 88) room)
  have c := r.trans (mul_le_mul_of_nonneg_left (sum_le_sum one) (by norm_num))
  rw [←mul_sum] at c
  unfold mean
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [c]

theorem full (d H s : ℕ) :
    mean d H s ≤ (steps (bits s):ℝ) *
      ((∑ b ∈ levels s, fraction b H) / (levels s).card) := by
  unfold mean fraction
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro b _
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (pairs d H s b).card ≤ (unresolved b H).card * steps (bits s) := by
    unfold pairs
    exact (card_le_card (filter_subset ..)).trans (by simp)
  rw [mul_comm]
  exact_mod_cast h
#print axioms control
#print axioms full
end
end LandingSupport
