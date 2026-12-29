import Proofs.ClassMerge

namespace WordClasses
open WordCover HeightGain OddCharge
open Classical

/-- The difference in uncovered weight, with nontruncation established by dropExact. -/
noncomputable def coverDrop (b B H d t : Nat) (w : Nat → Nat) :=
  weight b B (part (fun x => ¬ certified b B H d x) w) -
  weight b B (part (fun x => ¬ certified b B H t x) w)

theorem dropExact (b B H d t : Nat) (w : Nat → Nat) (h : d≤t) :
    coverDrop b B H d t w =
      total (keys t b B) (fun k => bit (marked t b B H k) *
        mass t b B (part (fun x => ¬ certified b B H d x) w) k) := by
  rw [coverDrop,remaining b B H d t w h,Nat.add_sub_cancel_left]

theorem crossUpper (b B H d t : Nat) (w : Nat → Nat) (h : d≤t) :
    cross t b B (part (certified b B H d) w)
      (part (fun x => ¬ certified b B H d x) w) ≤
    2 * weight b B w * coverDrop b B H d t w := by
  rw [dropExact _ _ _ _ _ _ h,cross]
  generalize keys t b B = l
  induction l with
  | nil => simp [total]
  | cons k l ih =>
    rw [total,total,Nat.mul_add]
    apply Nat.add_le_add _ ih
    have u : mass t b B (part (certified b B H d) w) k ≤
        weight b B w * bit (marked t b B H k) := by
      unfold mass weight
      rw [Nat.mul_comm,← TripleAverage.scale]
      apply HubVariance.mono
      intro i _
      split
      · rename_i e
        by_cases p : certified b B H d (b+i)
        · have m := (covered t b B H (b+i)).mp (WordCover.mono p h)
          rw [e] at m
          simp [part,bit,p,m]
        · simp [part,bit,p]
      · exact Nat.zero_le _
    rw [Nat.mul_assoc 2 (weight b B w),← Nat.mul_assoc (weight b B w)]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ u)

theorem markedMass (b B H d t : Nat) (w : Nat → Nat)
    (positive : ∀ i<B, Safe H (b+i) → 0<w (b+i)) (k : Key) :
    bit (marked t b B H k) ≤ mass t b B (part (certified b B H d) w) k := by
  by_cases p : marked t b B H k
  · rw [bit,if_pos p]
    obtain ⟨i,mem,s⟩ := p
    obtain ⟨hi,e⟩ := (member _ _ _ _ _).mp mem
    have c : certified b B H d (b+i) :=
      ⟨b+i,⟨by omega,by omega⟩,(equiv d).refl _,s⟩
    have a : bill (fun j => if j=i then 1 else 0) B = 1 :=
      (Competition.single B i (fun _ => 1)).trans (if_pos hi)
    apply Nat.le_trans (Nat.le_of_eq a.symm)
    apply HubVariance.mono
    intro j _
    by_cases r : j=i
    · subst j
      simpa [part,bit,c,e] using positive i hi s
    · simp [r]
  · simp [bit,p]

/-- Positivity is required only at potential safe witnesses in this interval. -/
theorem crossLower (b B H d t : Nat) (w : Nat → Nat) (h : d≤t)
    (positive : ∀ i<B, Safe H (b+i) → 0<w (b+i)) :
    2 * coverDrop b B H d t w ≤
    cross t b B (part (certified b B H d) w)
      (part (fun x => ¬ certified b B H d x) w) := by
  rw [dropExact _ _ _ _ _ _ h,cross]
  generalize keys t b B = l
  induction l with
  | nil => simp [total]
  | cons k l ih =>
    rw [total,total,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
      (markedMass b B H d t w positive k))) ih

end WordClasses
