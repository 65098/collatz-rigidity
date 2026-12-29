import FirstJoin

namespace CapMass

open FirstJoin

def hitCount : Nat → Nat → Nat → Nat
  | 0, num, den => if den ≤ num then 1 else 0
  | depth + 1, num, den =>
    if den ≤ num then 2 ^ (depth + 1)
    else hitCount depth num (2 * den) + hitCount depth (3 * num) (2 * den)

theorem hitBound (depth num den : Nat) :
    den * hitCount depth num den ≤ num * 2 ^ depth := by
  induction depth generalizing num den with
  | zero =>
    rw [hitCount]
    split <;> simp_all
  | succ depth ih =>
    rw [hitCount]
    split
    · rename_i large
      exact Nat.mul_le_mul_right _ large
    · have even := ih num (2 * den)
      have odd := ih (3 * num) (2 * den)
      rw [Nat.mul_assoc] at even
      rw [Nat.mul_assoc, Nat.mul_assoc 3] at odd
      rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem quarter (depth : Nat) : 4 * hitCount depth 1 4 ≤ 2 ^ depth := by
  simpa using hitBound depth 1 4

inductive ToOne (cap : Nat) : Nat → Prop where
  | stop (ok : 1 ≤ cap) : ToOne cap 1
  | advance {value : Nat} (ok : value ≤ cap) (rest : ToOne cap (step value)) :
    ToOne cap value

theorem grow {small large value : Nat} (le : small ≤ large) (path : ToOne small value) :
    ToOne large value := by
  induction path with
  | stop ok => exact .stop (Nat.le_trans ok le)
  | advance ok _ ih => exact .advance (Nat.le_trans ok le) ih

theorem cap_of_path {cap value : Nat} (path : ToOne cap value) : value ≤ cap := by
  cases path with
  | stop ok => exact ok
  | advance ok _ => exact ok

theorem twice (value : Nat) : step (2 * value) = value := by
  unfold step
  split <;> omega

theorem double_path {cap value : Nat} (ok : 2 * value ≤ cap) (path : ToOne cap value) :
    ToOne cap (2 * value) := by
  apply ToOne.advance ok
  rwa [twice]

def seed (param : Nat) := 48 * param + 5
def low (param : Nat) := 9 * param + 1
def partner (param : Nat) := 8 * low param
def peak (param : Nat) := 16 * low param

theorem peak_step (param : Nat) : step (seed param) = peak param := by
  unfold seed step peak low
  split <;> omega

theorem partner_bounded {bound param : Nat}
    (hi : peak param ≤ 2 * bound) (path : ToOne bound (low param)) :
    ToOne bound (partner param) := by
  unfold partner
  unfold peak at hi
  rw [show 8 * low param = 2 * (2 * (2 * low param)) by omega]
  exact double_path (by omega) (double_path (by omega) (double_path (by omega) path))

theorem entry_at_exact_height {bound param : Nat}
    (lo : bound < 2 * seed param) (hi : peak param ≤ 2 * bound)
    (path : ToOne bound (low param)) :
    seed param ≤ bound ∧ seed param % 3 ≠ 0 ∧
    bound < 2 * partner param ∧ partner param ≤ bound ∧ partner param % 3 ≠ 0 ∧
    bound < peak param ∧ ToOne bound (partner param) ∧
    ¬ ToOne (peak param - 1) (seed param) ∧ ToOne (peak param) (seed param) := by
  have mid := partner_bounded hi path
  have valid : seed param ≤ bound ∧ seed param % 3 ≠ 0 ∧
      bound < 2 * partner param ∧ partner param ≤ bound ∧
      partner param % 3 ≠ 0 ∧ bound < peak param := by
    unfold seed at lo
    unfold peak low at hi
    unfold seed partner peak low
    omega
  obtain ⟨small, unit, midLo, midHi, midUnit, top⟩ := valid
  refine ⟨small, unit, midLo, midHi, midUnit, top, mid, ?_, ?_⟩
  · intro prior
    have nextBound : ToOne (peak param - 1) (step (seed param)) := by
      generalize eq : seed param = value at prior ⊢
      cases prior with
      | stop _ => unfold seed at eq; omega
      | advance _ rest => exact rest
    rw [peak_step] at nextBound
    have contradiction := cap_of_path nextBound
    omega
  · apply ToOne.advance (by omega)
    rw [peak_step]
    apply ToOne.advance (Nat.le_refl _)
    have down : step (peak param) = partner param := by
      unfold peak partner
      rw [show 16 * low param = 2 * (8 * low param) by omega, twice]
    rw [down]
    exact grow (by omega) mid

theorem different_peaks {left right : Nat} (different : left ≠ right) :
    peak left ≠ peak right := by
  unfold peak low
  omega

#print axioms quarter
#print axioms entry_at_exact_height
#print axioms different_peaks

end CapMass
