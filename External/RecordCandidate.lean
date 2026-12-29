import RecordPoint

/-! A shortcut cut part-way through an odd block is already charged
the odd input starting that block. -/
namespace RecordCandidate
open CrossScale Clock24 Q1Retention RecordSplit RecordEncode Competition.WordClock
noncomputable section

theorem incomplete {x y : ℕ} {w : List ℕ} (a : Path x w y) (h : ℕ) (b : h ≤ w.sum) :
    odds x h ≤ w.length ∧ h ≤ (w.take (odds x h)).sum := by
  induction a generalizing h with
  | nil => simp only [List.sum_nil] at b; simp [show h=0 by omega,odds]
  | @cons x e z w y o p eq _ ih =>
    by_cases t : h = 0
    · simp [t,odds]
    have c := pathClock (Path.cons o p eq (.nil z))
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,add_zero] at c
    by_cases l : h ≤ e
    · have d := ChargeLanding.splitOdds x h (e-h)
      rw [Nat.add_sub_of_le l,c.2.1] at d
      have u := ChargeLanding.splitOdds x 1 (h-1)
      rw [Nat.add_sub_of_le (show 1 ≤ h by omega),show odds x 1=1 by simp [odds,run,o]] at u
      rw [show odds x h=1 by omega]
      simp [l]
    rw [List.sum_cons] at b
    obtain ⟨r,s⟩ := ih (h-e) (by omega)
    have u := ChargeLanding.splitOdds x e (h-e)
    rw [Nat.add_sub_of_le (by omega),c.1,c.2.1] at u
    rw [u,Nat.add_comm 1,List.length_cons,List.take_succ_cons,List.sum_cons]
    omega

theorem long {b r h : ℕ} (o : b%2=1) (a : fast (word b r)) (l : h ≤ (word b r).sum) :
    10*h ≤ 19*odds b h := by
  obtain ⟨u,v⟩ := incomplete (path o r) h (by rw [List.sum_reverse]; exact l)
  rw [List.length_reverse] at u
  exact (Nat.mul_le_mul_left 10 v).trans (RecordSplit.forward a u)

theorem either {x b i r : ℕ} (o : b%2=1) (a : fast (word b r))
    (e : S^[r] b = S^[i] x) (h : ℕ) :
    (∃ t ≤ h, ∃ i, run b t = S^[i] x) ∨ 10*h ≤ 19*odds b h := by
  by_cases l : h ≤ (word b r).sum
  · exact Or.inr (long o a l)
  have u := (pathClock (path o r)).1
  rw [List.sum_reverse] at u
  exact Or.inl ⟨_, le_of_not_ge l, i, u.trans e⟩

open RecordShare in
theorem cover {x b i j : ℕ} (o : b%2=1) (a : RecordShare.enters x b i j) (h : ℕ) :
    (∃ t ≤ h, ∃ i, run (z b j) t = S^[i] x) ∨ 10*h ≤ 19*odds (z b j) h :=
  either (PeriodSpine.oddIter (by omega) o (t b j)) (pieces b j).1 (RecordShare.cut a).1 h

#print axioms incomplete
#print axioms long
#print axioms cover
end
end RecordCandidate
