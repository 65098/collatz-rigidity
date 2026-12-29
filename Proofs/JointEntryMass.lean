import JointEntry
import Proofs.FreshMass

namespace JointEntry
open CrossScale Clock24 FirstClock WordCover OddCharge TripleAverage
open Classical

theorem indicatorSum (x y d n : Nat) (odd : y%2=1) (pos : 0<d) :
    bit (EndKey x y d n) =
    bill (fun i => bit (Fresh x (run y d) (odds y d) (i+1))) n := by
  induction n with
  | zero => simp [bill,bit,base x y d odd pos]
  | succ n ih =>
    rw [bill,← ih,← increment]
    by_cases e : EndKey x y d n
    · simp [bit,e,grow x y d n e]
    · by_cases h : EndKey x y d (n+1) <;> simp [bit,e,h]

/-- A fixed source filter can be applied before or after splitting by first time. -/
theorem weightedEntries (x d n Y : Nat) (w : Nat → Nat) (pos : 0<d)
    (support : ∀ y<Y, y%2≠1 → w y=0) :
    bill (fun y => w y * bit (EndKey x y d n)) Y =
    bill (fun i => bill (fun y => w y * bit (Fresh x (run y d) (odds y d) (i+1))) Y) n := by
  rw [swap (fun i y => w y * bit (Fresh x (run y d) (odds y d) (i+1)))]
  apply Competition.sumEq
  intro y hy
  rw [scale]
  by_cases h : y%2=1
  · rw [indicatorSum _ _ _ _ h pos]
  · simp [support y hy h]

theorem exactEntries (x d n Y : Nat) (pos : 0<d) (q : 0<odds x n) :
    Competition.exactCount Y (odds x n) (run x n) (d+n) =
    bill (fun i => bill (fun y => bit (y%2=1) * bit (Fresh x (run y d) (odds y d) (i+1))) Y) n := by
  rw [← weightedEntries x d n Y (fun y => bit (y%2=1)) pos (by
    intro y _ h; simp [bit,h]),Competition.exactCount,if_neg (by omega)]
  apply Competition.sumEq
  intro y _
  by_cases o : y%2=1
  · by_cases h : EndKey x y d n
    · simp [Competition.cell,bit,o,h,h.1,h.2,EndKey]
    · unfold EndKey at h
      simp [Competition.cell,bit,o,EndKey,h]
  · simp [Competition.cell,bit,o]

end JointEntry
