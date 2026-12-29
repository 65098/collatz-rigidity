import OddInflow

namespace FirstJoin

theorem transfer_to_common_cap {base bound : Nat} {source route : Nat → Nat}
    (hs : Walk source) (hr : Walk route) (low : base ≤ bound)
    (high : bound < route 0) (drop : DropsTo route base)
    (hit : LandsAt source (route 0) (route 0)) :
    LandsAt source bound base := by
  obtain ⟨duration, _, endAt, above⟩ := drop
  obtain ⟨moment, eq, _, before⟩ := hit
  have tail := same_tail hs hr eq
  have finalEq : source (moment + duration) = base := by
    rw [tail, Nat.zero_add, endAt]
  refine ⟨moment + duration, finalEq, by rw [finalEq]; exact low, ?_⟩
  · intro earlier lt
    by_cases prior : earlier < moment
    · exact Nat.lt_trans high (before earlier prior)
    · have align := tail (earlier - moment)
      rw [show moment + (earlier - moment) = earlier by omega, Nat.zero_add] at align
      rw [align]
      exact Nat.lt_of_lt_of_le high (above _ (by omega))

theorem direct_pair {bound first second peak : Nat}
    (large : 100 ≤ bound) (lo : 3 * bound ≤ 5 * first)
    (hi : 20 * first ≤ 13 * bound) (parity : first % 4 = 3)
    (unit : first % 3 = 2) (eq : peak = 3 * first + 1)
    (half : 2 * second = peak) :
    bound < 2 * first ∧ first ≤ bound ∧ bound < 2 * second ∧
    second ≤ bound ∧ second % 3 = 2 ∧ bound < peak ∧ peak ≤ 2 * bound ∧
    step first = peak ∧ step peak = second ∧ peak < step second := by
  have oddFirst : first % 2 ≠ 0 := by omega
  have oddSecond : second % 2 ≠ 0 := by omega
  have evenPeak : peak % 2 = 0 := by omega
  simp only [step, if_neg oddFirst, if_pos evenPeak, if_neg oddSecond]
  omega

#print axioms transfer_to_common_cap
#print axioms direct_pair

end FirstJoin
