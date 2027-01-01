import SieveInterval
open RankAudit RankAudit.Clock Finset
open scoped Classical
noncomputable section
namespace Q2Audit

theorem floorPos {Y d : ℕ} (hy : 2*3^d*3^d < Y) : 0 < floorLog Y d := by
  have h : 2*3^d < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hy
  unfold floorLog
  exact sub_pos.mpr (Real.log_lt_log (by positivity) (by exact_mod_cast h))

def overhead (P X d : ℕ) : ℝ := ((3*d+2 : ℕ):ℝ) * 2^(3*d+2) * ((P:ℝ)+1) * Real.log X

theorem lineBill {Y X b d t P : ℕ} (ht : 0 < t) (lim : t ≤ 3*d+1)
    (hy : 2 * 3^d * 3^d < Y) (hp : 0 < P) (xp : 0 < X) :
    (∑ x ∈ lines Y X b d t, charge P (floorLog Y d) x) ≤
    (∑ _x ∈ lines Y X b d t, 4 * Real.log P) + 2^(3*d+2) * (((P:ℝ)+1)*Real.log X) := by
  rw [← splitLine Y X b d t (charge P (floorLog Y d)),← splitLine Y X b d t (fun _ => 4*Real.log P)]
  apply le_trans (sum_le_sum fun z _ => fiberBill (z:=z) ht hy hp xp)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  have : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
  gcongr
  all_goals norm_num

theorem chargeEq (T : Finset ℕ) (P : ℕ) (L : ℝ) (pos : Pos T) :
    ∑ x ∈ T, charge P L x = ((smooth P T).card : ℝ)*L := by
  have e : T.filter (small P) = smooth P T := by
    ext x
    rw [mem_filter,smooth,mem_sdiff,large,mem_filter]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rintro ⟨_,p,pr,l,d⟩
      exact l.not_ge (h p (Nat.mem_primeFactors.mpr ⟨pr,d,(pos x hx).ne'⟩))
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun p hp => le_of_not_gt ?_⟩
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      exact fun l => h ⟨hx,p,pr,l,d⟩
  unfold charge
  rw [← sum_filter,e,sum_const,nsmul_eq_mul]

theorem totalBill {Y X b d P : ℕ} (hy : 2 * 3^d * 3^d < Y)
    (cap : X ≤ Y*2^d) (hp : 0 < P) (xp : 0 < X) :
    (∑ y ∈ (shell Y X b d).targets, ((smooth P (tree y X b d)).card : ℝ)) *
        floorLog Y d ≤
    (shell Y X b d).mass * (4*Real.log P) + overhead P X d + Y * floorLog Y d := by
  have f := floorPos hy
  have lg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
  have pg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast hp)
  let V := 2^(3*d+2) * (((P:ℝ)+1)*Real.log X)
  have h (t : ℕ) (ht : t ∈ range (3*d+2)) :
      (∑ x ∈ lines Y X b d t, charge P (floorLog Y d) x) ≤
        (∑ _x ∈ lines Y X b d t, 4 * Real.log P) + V +
        (if t = 0 then (Y:ℝ)*floorLog Y d else 0) := by
    by_cases z : t = 0
    · subst t
      rw [if_pos rfl]
      have inc : lines Y X b d 0 ⊆ Ico Y (2*Y) := by
        intro x hx
        have hx' := (mem_filter.mp (memLine.mp hx).2.2.2.2).1
        simpa [run] using hx'
      have sz := card_le_card inc
      rw [Nat.card_Ico,show 2*Y-Y = Y by omega] at sz
      apply le_add_of_nonneg_of_le (by unfold V; positivity)
      calc
        _ ≤ ∑ _x ∈ lines Y X b d 0, floorLog Y d := by
          apply sum_le_sum
          intro x _
          unfold charge
          split <;> linarith
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr
    · rw [if_neg z,add_zero]
      exact lineBill (Nat.pos_of_ne_zero z) (Nat.le_of_lt_succ (mem_range.mp ht)) hy hp xp
  have a := sum_le_sum h
  rw [shellSum hy cap (charge P (floorLog Y d)),sum_add_distrib,sum_add_distrib,
    shellSum hy cap (fun _ => 4 * Real.log P),sum_const,card_range,nsmul_eq_mul,
    sum_ite_eq',if_pos (mem_range.mpr (by omega))] at a
  simp_rw [chargeEq _ P _ (positive _ _ _ _),sum_const,nsmul_eq_mul] at a
  rw [← sum_mul,← sum_mul] at a
  unfold overhead
  unfold V at a
  simp only [← mul_assoc] at a ⊢
  exact a
end Q2Audit
#print axioms Q2Audit.totalBill
