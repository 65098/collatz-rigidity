import UnitWordResidual
import UnitWordPrice
import UnitBudgetFloor
import UnitBudgetJoin
import UnitTailGood

/-! Assemble the finite prefix estimates into a uniform floor on Syracuse units. -/
namespace UnitWord
open Finset UnitBudget UnitBudgetPrice UnitTail UnitBudgetWords
open StreamEdge (rho)
noncomputable section

def G (B i : ℕ) := op (good B i) (rho (k i))

theorem shape (B i : ℕ) :
    ∀ w ∈ good B i, w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w := by
  intro w hw
  obtain ⟨l,_,d⟩ := mem_good.mp hw
  have u := (d i le_rfl).2
  rw [List.take_of_length_le l.le] at u
  exact ⟨l,u,fun j hj => (d j (hj.trans l.le)).1⟩

theorem initial (i : ℕ) : (3:ℝ)^depth i / 2 ≤ ∑ y ∈ range (3^depth i), G 500 i y := by
  have a : mean (k i + i) (G 500 i) =
      mean (k i) (rho (k i)) * ∑ w ∈ good 500 i, (1/2:ℝ)^w.sum :=
    sum_mean (good_words 500 i) (rho_period (k i))
  rw [Nat.add_comm (k i),rho_mean,one_mul] at a
  have b : 1/2 ≤ mean (depth i) (G 500 i) := (good_bound i).trans a.ge
  unfold mean at b
  rw [le_div_iff₀ (by positivity)] at b
  linarith only [b]

theorem stable (B i y a : ℕ) (h : y ≡ a [MOD 3^depth i]) : G B i y = G B i a := by
  have r : Function.Periodic (G B i) (3^depth i) := by
    rw [depth,Nat.add_comm]
    exact sum_period (good_words B i) (rho_period (k i))
  exact (r.map_mod_nat y).symm.trans ((congrArg (G B i) h).trans (r.map_mod_nat a))

theorem compare_good (B i q : ℕ) (l : 32 ≤ i) (r : 8*q ≤ i) (a : k i ≤ q) (y : ℕ) :
    G B i y - op (good B i) (rho q) y ≤ fee B i * SyracuseSmooth.err (k i) := by
  have e := (abs_le.mp (mix (shape B i) r (by unfold k; omega : 1 ≤ k i) a y)).1
  change _ ≤ op (good B i) (rho q) y - G B i y at e
  linarith only [e]

theorem fill (B i : ℕ) (l : 32 ≤ i) (n : ℕ) (a : n = depth i ∨ n = depth i + 1)
    (y : ℕ) : G B i y - price (charge B) i ≤ rho n y := by
  have t : 8*(n-i) ≤ i ∧ k i ≤ n-i ∧ n-i+i=n := by
    unfold depth k at *
    omega
  have e := compare_good B i (n-i) l t.1 t.2.1 y
  have b := UnitBudgetWords.bound (fun w hw => (good_words B i w hw).1) (n-i) y
  rw [t.2.2] at b
  linarith only [e,b,mix_le B i]

theorem transition (B i : ℕ) (l : 32 ≤ i) (y : ℕ) :
    G B i y - price (charge B) i ≤ G B (i+1) y := by
  let q := k (i+1)
  have t : k i ≤ i ∧ 8*(q+(k i+1)) ≤ i-k i ∧ 8*(q+1) ≤ i ∧ k i ≤ q+1 := by
    unfold q k
    omega
  have j := UnitBudgetJoin.join (m:=i-k i) (h:=k i)
    (fun a ha => (good_words B (i-k i) a ha).1)
    (fun w hw => ⟨(good_words B i w hw).1.trans (Nat.sub_add_cancel t.1).symm,
      take_good hw (Nat.sub_le _ _)⟩)
    (fun w hw => take_good (B:=B) (i:=i+1) hw (by omega))
    (fun w hw => (center_words (k i+1) w hw).1)
    (UnitTail.keep t.1) q y
  have u := j.trans (residual_bound (shape B (i-k i)) t.2.1 y)
  have e := compare_good B i (q+1) l t.2.2.1 t.2.2.2 y
  change op (good B i) (rho (q+1)) y - G B (i+1) y ≤ _ at u
  linarith only [u,e,charge_le B i]

theorem bounds : UnitBudgetFloor.Bounds (G 500) (charge 500) 32 :=
  ⟨fun i _ => initial i, fun i _ => stable 500 i, transition 500, fill 500⟩

theorem uniform : ∃ c : ℝ, 0 < c ∧ PeriodFloor.Floor c :=
  UnitBudgetFloor.uniform bounds

#print axioms bounds
#print axioms uniform
end
end UnitWord
