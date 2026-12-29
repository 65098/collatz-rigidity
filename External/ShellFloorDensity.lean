import ShellFloorLift
import ShellFloorBand
import FloorLaw
import ShellFloorOdd
/-! An invariant colour supported above a fixed floor has exponentially
small density in that floor's binary length. -/
namespace ShellFloorDensity
open scoped Classical
open Finset Filter CrossScale Q3ShellCount FloorLaw MinOrdinary PeriodPropagation ShellInput
noncomputable section
variable {P : ℕ → Prop} {h H L : ℕ}

def row (P : ℕ → Prop) (h : ℕ) :=
  (box h).filter (fun b => b%2=1 ∧ P b ∧ ready b)

def band (P : ℕ → Prop) (H : ℕ) :=
  (Ico H (100*H)).biUnion (row P)

theorem cost_nonneg (L : ℕ) : 0 ≤ cost L := by
  have c := NearMix.base_pos.trans_le NearMix.le_C
  have s := ShellSum.nonneg
  have p := ShellSharp.rate_pos
  unfold cost
  positivity

theorem shell (a : density P / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    density P / 6 ≤ ∑ b ∈ row P h, (1:ℝ)/b := by
  apply le_trans (b := ∑ _b ∈ row P h, (1:ℝ)/2^(h+1))
  · rw [sum_const, nsmul_eq_mul, mul_one_div, pow_succ, div_mul_eq_div_div]
    linarith
  apply sum_le_sum
  intro b hb
  have v := mem_Ico.mp (mem_filter.mp hb).1
  have p : 0 < b := lt_of_lt_of_le (by positivity) v.1
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast v.2.le)

theorem disjoint (P : ℕ → Prop) (H : ℕ) :
    Set.PairwiseDisjoint (↑(Ico H (100*H)) : Set ℕ) (row P) := by
  have aux {i j : ℕ} (l : i<j) : Disjoint (row P i) (row P j) := by
    apply disjoint_left.mpr
    intro b hb hc
    exact (mem_Ico.mp (mem_filter.mp hb).1).2.not_ge
      ((Nat.pow_le_pow_right (by decide : 0<2) l).trans (mem_Ico.mp (mem_filter.mp hc).1).1)
  intro i _ j _ ne
  exact (lt_or_gt_of_ne ne).elim aux (fun l => (aux l).symm)

theorem collect (a : ∀ h ≥ H, density P / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    (99:ℝ)*H*(density P / 6) ≤ ∑ b ∈ band P H, (1:ℝ)/b := by
  rw [band, sum_biUnion (disjoint P H)]
  have w : ((Ico H (100*H)).card:ℝ) = 99*H := by
    rw [Nat.card_Ico, show 100*H-H=99*H by omega]
    push_cast
    rfl
  rw [←w,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun h hh => shell (a h (mem_Ico.mp hh).1)

theorem members (a : ∀ x, P (T x) ↔ P x)
    (p : ∀ x, 0<x → P x → 2^L ≤ x) :
    ∀ b ∈ band P H, b%2=1 ∧ b<2^(100*H) ∧ ready b ∧ ∀ i, 2^L ≤ run b i := by
  intro b hb
  obtain ⟨h,hh,u⟩ := mem_biUnion.mp hb
  obtain ⟨r,o,q,v⟩ := mem_filter.mp u
  refine ⟨o,(mem_Ico.mp r).2.trans_le (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hh).2),v,?_⟩
  intro i
  apply p _ (Q1SparseRun.positive b (by omega) i)
  induction i with
  | zero => exact q
  | succ i ih => exact (a _).mpr ih

theorem estimate (l : 64 ≤ L) (a : ∀ x, P (T x) ↔ P x)
    (p : ∀ x, 0<x → P x → 2^L ≤ x) (u : 1 ≤ H)
    (q : ∀ h ≥ H, density P / 3 ≤ ((row P h).card:ℝ) / 2^h) :
    saved * density P ≤ 15 * cost L := by
  have z := (mul_le_mul_of_nonneg_left (collect q) saved_pos.le).trans
    (ShellFloorBand.total (H:=100*H) l (members a p))
  have e : ((241*(100*H)/100+1:ℕ):ℝ) ≤ 242*H := by
    exact_mod_cast (show 241*(100*H)/100+1 ≤ 242*H by omega)
  have v := z.trans (mul_le_mul_of_nonneg_right e (cost_nonneg L))
  have r : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from u)
  apply le_of_mul_le_mul_left _ r
  linarith only [v,mul_nonneg r.le (cost_nonneg L)]

theorem total (l : 64 ≤ L) (a : ∀ x, P (T x) ↔ P x)
    (p : ∀ x, 0<x → P x → 2^L ≤ x) :
    saved * density P ≤ 15 * cost L := by
  rcases le_or_gt (density P) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos saved_pos.le e).trans
      (mul_nonneg (by norm_num) (cost_nonneg L))
  obtain ⟨H, q⟩ := eventually_atTop.mp (ShellFloorOdd.lower a e)
  exact estimate l a p (H:=H+1) (by omega) (fun h v => q h (by omega))

#print axioms collect
#print axioms estimate
#print axioms total
end
end ShellFloorDensity
