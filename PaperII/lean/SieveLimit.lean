import SieveScale
namespace Q2Audit
open RankAudit RankAudit.Clock Finset Filter Topology
noncomputable section
namespace Regime
variable {Y X b n : ℕ}

def decay (n : ℕ) : ℝ := 24 * (n:ℝ) * (3/4:ℝ)^n

theorem massRatio (h : Regime Y X b n) :
    (Y:ℝ) / (shell Y X b (n+1)).mass ≤ decay n := by
  rw [div_le_iff₀ h.massPos,decay,div_pow]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  apply h.weight.trans
  exact le_of_eq (by field_simp)

theorem zeros (h : Regime Y X b n) :
    (shell Y X b (n+1)).zeroCost ≤ decay n := by
  have l : (shell Y X b (n+1)).targets.card ≤ Y := by
    unfold shell
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico];omega
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr l) h.massPos.le) h.massRatio

def smallError (Y n : ℕ) : ℝ :=
    (56 * Real.log 2) * (((n:ℝ)+1)/Real.log Y) + 5 * decay n

theorem bill (h : Regime Y X b n) :
    (shell Y X b (n+1)).smoothCost (cutoff (n+1)) ≤ smallError Y n := by
  have hp := cut_ge (n+1)
  have f := floorPos h.high
  have ylg : 0 < Real.log Y := by
    apply Real.log_pos
    have v : 1 < Y := by
      have := Nat.one_le_pow (n+1) 3 (by decide)
      have := h.room
      omega
    exact_mod_cast v
  let W := (shell Y X b (n+1)).mass
  let L := floorLog Y (n+1)
  have wp : 0 < W := h.massPos
  obtain ⟨hx,hy,hp'⟩ := h.logSize
  have ydec : (Y:ℝ) ≤ decay n * W := (div_le_iff₀ wp).mp h.massRatio
  have H := totalBill (b:=b) h.high h.cap (lt_trans (by decide : 0 < 3) hp) h.pos
  have m : 4 * Real.log (cutoff (n+1)) ≤
      (56 * Real.log 2) * (((n:ℝ)+1)/Real.log Y) * L := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ ylg]
    calc
      _ ≤ 4 * (7 * ((n:ℝ)+1) * Real.log 2) * (2*L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp' (by norm_num)) hy ylg.le
          (by have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num);positivity)
      _ = _ := by ring
  have oh : overhead (cutoff (n+1)) X (n+1) ≤ (Y:ℝ) * (4*L) :=
    h.overheadSize.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  unfold Window.smoothCost Window.cost
  rw [div_le_iff₀ h.massPos]
  apply le_of_mul_le_mul_right _ f
  apply H.trans
  unfold smallError
  have a := mul_le_mul_of_nonneg_left m wp.le
  have g := mul_le_mul_of_nonneg_right ydec f.le
  unfold W L at *
  linarith only [a,g,oh]

theorem errBound (h : Regime Y X b n) :
    let w := shell Y X b (n+1)
    w.err (fun y => w.r y - w.c y) ≤ smallError Y n + decay n :=
  ((shell Y X b (n+1)).rank_core _ h.good).trans (add_le_add h.bill h.zeros)

theorem tendDecay : Tendsto decay atTop (𝓝 0) := by
  have q := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 24
  simpa only [decay,mul_zero,← mul_assoc] using q

variable {Ys Xs bs : ℕ → ℕ}
theorem rankCore (h : ∀ᶠ n in atTop, Regime (Ys n) (Xs n) (bs n) n)
    (tall : Tendsto (fun n : ℕ => ((n:ℝ)+1)/Real.log (Ys n)) atTop (𝓝 0)) :
    Tendsto (fun n => let w := shell (Ys n) (Xs n) (bs n) (n+1)
                      w.err (fun y => w.r y - w.c y)) atTop (𝓝 0) := by
  have up := ((tall.const_mul (56*Real.log 2)).add (tendDecay.const_mul 5)).add tendDecay
  simp only [mul_zero,zero_add] at up
  exact tendsto_const_nhds.squeeze' up
    (Eventually.of_forall fun n => Window.err_nonneg _ _) (h.mono fun _ i => i.errBound)
end Regime
end
end Q2Audit
#print axioms Q2Audit.Regime.rankCore
