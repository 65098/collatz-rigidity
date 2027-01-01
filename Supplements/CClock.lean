import GuardSummit

namespace CClock
open CrossScale Clock24 GuardSwitch GuardSummit

set_option maxHeartbeats 3000000

def clear (y : Nat) : Bool :=
  y % 3 == 0 || (List.range 15).all fun i =>
    (List.range 15).all fun t => run y i != run 239 t

theorem box14 : Check 239 14 := by
  have cert : (List.range 239).all clear = true := by decide +kernel
  intro y hy u i hi t ht
  have ok := List.all_eq_true.mp cert y (List.mem_range.mpr hy)
  simp only [clear, Bool.or_eq_true, beq_iff_eq, u, false_or] at ok
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row t (List.mem_range.mpr (by omega))
  simpa using cell

theorem collision : ¬Strong 239 6 := by
  intro h
  exact h 6 (by decide) 167 (by decide) (by decide) 15 (by decide +kernel)

theorem box : Check 239 6 :=
  fun y hy u i hi t ht => box14 y hy u i (by omega) t (by omega)

theorem fail15 : ¬Check 239 15 := by
  intro h
  exact h 167 (by decide) (by decide) 15 (by decide) 6 (by decide) (by decide +kernel)

def safe : Nat → Nat → Bool
  | 0, _ => false
  | n+1, y => y ≤ 2 || ((List.range 6).all (fun t => y != run 239 t) && safe n (T y))

theorem safe_sound (n y : Nat) (p : safe n y = true) (i t : Nat) (ht : t ≤ 5) :
    run y i ≠ run 239 t := by
  induction n generalizing y i with
  | zero => simp [safe] at p
  | succ n ih =>
    simp only [safe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at p
    rcases p with h|⟨q,r⟩
    · have small : run y i ≤ 2 := by
        clear ih
        induction i with
        | zero => exact h
        | succ j hj => rw [run]; unfold T; split <;> omega
      have cert : (List.range 6).all (fun j => 2 < run 239 j) = true := by decide +kernel
      have big := List.all_eq_true.mp cert t (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at big
      omega
    · cases i with
      | zero =>
        have cell := List.all_eq_true.mp q t (List.mem_range.mpr (by omega))
        simpa [run] using cell
      | succ j =>
        rw [Nat.add_comm, shifted]
        exact ih (T y) r j

theorem strong5 : Strong 239 5 := by
  have cert : (List.range 239).all (fun y => y%3 == 0 || safe 82 y) = true := by decide +kernel
  intro t ht y hy u i
  have ok := List.all_eq_true.mp cert y (List.mem_range.mpr hy)
  simp only [Bool.or_eq_true, beq_iff_eq, u, false_or] at ok
  exact safe_sound 82 y ok i t ht

#print axioms strong5
#print axioms box14
#print axioms fail15
#print axioms box
#print axioms collision
end CClock
#print axioms CClock.safe_sound
