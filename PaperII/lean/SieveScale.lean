import SieveMass
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
noncomputable section

structure Regime (Y X b n : ℕ) : Prop where
  band : b ≤ n+1
  tall : 2^(20*(n+1)) ≤ Y
  depth : 4 ≤ n
  source : 2^(2*(n+1))*Y ≤ 3^(n+1)*(X+1)
  cap : X ≤ Y*2^(n+1)
  pos : 0 < X

namespace Regime
variable {Y X b n : ℕ}

theorem three (d : ℕ) : 3^d ≤ 2^(2*d) := by
  rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _

theorem high (h : Regime Y X b n) : 2*3^(n+1)*3^(n+1) < Y := by
  apply lt_of_lt_of_le _ h.tall
  calc
    _ ≤ 2*2^(2*(n+1))*2^(2*(n+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (three _)) (three _)
    _ = 2^(2*(n+1)+1+2*(n+1)) := by rw [pow_add,pow_succ']
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem room (h : Regime Y X b n) : 12*3^(n+1) ≤ Y := by
  apply le_trans _ h.tall
  calc
    _ ≤ 2^4 * 2^(2*(n+1)) := Nat.mul_le_mul (by decide) (three _)
    _ = _ := (pow_add (2:ℕ) 4 (2*(n+1))).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem weight (h : Regime Y X b n) :
    (Y:ℝ) * 4^n ≤ 24 * n * 3^n * (shell Y X b (n+1)).mass := by
  have q : Y ≤ 8*3^(n+1)*(Y/(4*3^(n+1))) := by
    have v := Nat.lt_mul_div_succ Y (by positivity : 0 < 4*3^(n+1))
    have r : 1 ≤ Y/(4*3^(n+1)) := Nat.div_pos (by have := h.room;omega) (by positivity)
    nlinarith [Nat.mul_le_mul_left (3^(n+1)) r]
  have a := Nat.mul_le_mul q (Nat.four_pow_lt_mul_centralBinom n h.depth).le
  have d := Nat.cast_le (α:=ℝ) |>.mpr a
  push_cast at d
  have m := massLower h.band h.high h.room h.source h.cap
  apply d.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 24*n*3^n))
  rw [pow_succ];exact le_of_eq (by ring)

theorem massPos (h : Regime Y X b n) : 0 < (shell Y X b (n+1)).mass := by
  have q := h.weight
  have : 0 < Y := by have := h.high;omega
  by_contra! neg
  exact (not_lt_of_ge (q.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg))) (by positivity)

theorem good (h : Regime Y X b n) : (shell Y X b (n+1)).Good (cutoff (n+1)) := by
  refine ⟨h.massPos,fun y hy => ⟨positive _ _ _ _,?_⟩⟩
  exact actualSep h.high (mem_Ico.mp (mem_filter.mp hy).1).1 h.cap

theorem cutSize (d : ℕ) : cutoff d ≤ 2^(5*d+2) := by
  unfold cutoff
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (three d)) (three d)).trans
  rw [← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun i : ℕ => 2^i) (by omega))

theorem overheadSize (h : Regime Y X b n) :
    overhead (cutoff (n+1)) X (n+1) ≤ Y * Real.log X := by
  let d := n+1
  have q : cutoff d + 1 ≤ 2^(5*d+3) := by
    rw [show 5*d+3=5*d+2+1 by omega,pow_succ]
    have := cutSize d
    have := cut_ge d
    omega
  have l : (3*d+2)*2^(3*d+2)*(cutoff d+1) ≤ Y := by
    apply le_trans _ h.tall
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=3*d+2)).le) q).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold d;omega)
  unfold overhead
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast h.pos))
  exact_mod_cast l

theorem logSize (h : Regime Y X b n) :
    Real.log X ≤ 4 * floorLog Y (n+1) ∧ Real.log Y ≤ 2 * floorLog Y (n+1) ∧
    Real.log (cutoff (n+1)) ≤ 7 * ((n:ℝ)+1) * Real.log 2 := by
  have yp : 0 < Y := by have := h.high;omega
  have sq : (2*3^(n+1))^2 ≤ Y := by
    apply le_trans _ h.tall
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (three (n+1))) 2).trans
    rw [← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : Real.log (((2*3^(n+1):ℕ):ℝ)^2) ≤ Real.log Y :=
    Real.log_le_log (by positivity) (by exact_mod_cast sq)
  rw [Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  have h2 : Real.log X ≤ Real.log ((Y:ℝ)^2) := by
    have le : 2^(n+1) ≤ Y := (Nat.pow_le_pow_right (by decide) (by omega : n+1 ≤ 20*(n+1))).trans h.tall
    have : X ≤ Y^2 := h.cap.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ le)
    apply Real.log_le_log (by have := h.pos; positivity)
    exact_mod_cast this
  rw [Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  unfold floorLog
  refine ⟨by linarith,by linarith,?_⟩
  have hp := cut_ge (n+1)
  have a : Real.log (cutoff (n+1)) ≤ Real.log ((2:ℝ)^(5*(n+1)+2)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast cutSize (n+1))
  rw [Real.log_pow] at a
  push_cast at a
  exact a.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num)))
end Regime
end
end Q2Audit
